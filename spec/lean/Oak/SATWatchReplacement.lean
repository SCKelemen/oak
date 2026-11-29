import Oak.SATFirstWatchMiss

/-! A successful suffix scan after a linked prefix of true blocker hits. -/
namespace Oak.SATPropagation.WatchReplacement

open Oak WatchVisit WatchVisit.Semantics WatchSearch WatchSearch.Relocation FirstWatchMiss

/-- The descriptor tables lie below the literal store. The cursor table lies
beyond all four regions touched by a watch relocation. -/
structure Layout (l : SatLayout) (m : Array UInt32) : Prop where
  regions : Regions l m
  starts : l.starts_at.toNat + l.clause_cap.toNat ≤ l.store_at.toNat
  lengths : l.lengths_at.toNat + l.clause_cap.toNat ≤ l.store_at.toNat
  scratch : l.learnt_at.toNat ≤ l.remap_at.toNat
  cursors : Fits m l.remap_at l.clause_cap.toNat

private theorem validLast {l m stop ns} (chain : Chain l m stop ns) (prev : UInt32)
    (base : prev ≠ SAT_NONE → prev.toNat < 2 * l.clause_cap.toNat) :
    ns.getLastD prev ≠ SAT_NONE → (ns.getLastD prev).toNat < 2 * l.clause_cap.toNat := by
  induction ns generalizing prev with
  | nil => exact base
  | cons n ns ih =>
    rw [List.getLastD_cons]
    exact ih chain.2.2.2 n (fun _ => chain.1)

/-- A reached watch supplies the physical relocation bounds for any suffix slot. -/
theorem admitted {l s circ ns node w slot}
    (atNode : Reached l s circ ns node w) (lo : 2 ≤ slot) (hi : slot < w.width) :
    Relocation.Admitted l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.start w.width slot := by
  have bounded := atNode.physical.nodeTable
  have same : (node ^^^ 1).toNat / 2 = node.toNat / 2 := by
    simp only [UInt32.toNat_xor, UInt32.toNat_one]
    change (node.toNat ^^^ 1) / 2^1 = node.toNat / 2^1
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
    simp [Nat.shiftRight_eq_div_pow]
  have valid := (atNode.clause.active slot hi).1
  unfold SATEnqueue.varIndex at valid
  obtain ⟨rest, _, links⟩ := atNode.member
  have pre := ((chain_append _ _ _ _ _).mp links).1
  exact ⟨atNode.clause.stored, UInt32.le_iff_toNat_le.mp lo, UInt32.lt_iff_toNat_lt.mp hi, atNode.headIndex,
    by omega, bounded, by omega, validLast pre SAT_NONE (fun bad => (bad rfl).elim)⟩

private theorem slotAddr {l : SatLayout} {start width i : UInt32}
    (room : l.store_at.toNat + start.toNat + width.toNat ≤ 2^32) (inside : i.toNat < width.toNat) :
    (l.store_at + start + i).toNat = l.store_at.toNat + start.toNat + i.toNat := by
  simp only [UInt32.toNat_add, Nat.mod_eq_of_lt (show l.store_at.toNat + start.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show l.store_at.toNat + start.toNat + i.toNat < 2^32 by omega)]

private theorem decode {l : SatLayout} {m : Array UInt32} {c start width : UInt32}
    (hs : m.getD (l.starts_at.toNat + c.toNat) 0 = start) (hw : m.getD (l.lengths_at.toNat + c.toNat) 0 = width)
    (room : l.store_at.toNat + start.toNat + width.toNat ≤ 2^32) (a : RupCheck.Assignment) :
    RupCheck.SatisfiesClause a (clauseAt l m c) ↔
      ∃ i : UInt32, i.toNat < width.toNat ∧ RupCheck.Holds a (SATModel.literal (literal l m start i)) := by
  unfold RupCheck.SatisfiesClause clauseAt
  simp only [hs, hw, SATModel.rawClause, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, yes⟩
    have narrow : (UInt32.ofNat i).toNat = i := Nat.mod_eq_of_lt (by have := width.toNat_lt; omega)
    have inside : (UInt32.ofNat i).toNat < width.toNat := by rwa [narrow]
    exact ⟨_, inside, by simpa only [literal, slotAddr room inside, narrow] using yes⟩
  · rintro ⟨i, hi, yes⟩
    exact ⟨_, ⟨_, ⟨i.toNat,hi,rfl⟩, rfl⟩, by simpa only [literal, slotAddr room hi] using yes⟩

private theorem index_bound {l s circ ns node w} (atNode : Reached l s circ ns node w) :
    w.clause.toNat < l.clause_cap.toNat := by
  rw [← atNode.read]
  change (node >>> (1 : UInt32)).toNat < _
  simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have bound := atNode.physical.nodeTable
  change node.toNat / 2 < l.clause_cap.toNat; omega

/-- The cursor written after this move is the unwrapped descriptor address. -/
theorem cursor_addr {l s circ ns node w} (atNode : Reached l s circ ns node w) (layout : Layout l s.mem) :
    (l.remap_at + w.clause).toNat = l.remap_at.toNat + w.clause.toNat := by
  have cap := index_bound atNode
  have room := layout.cursors.2
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem clause_after {l s circ ns node w slot nextCursor} (atNode : Reached l s circ ns node w)
    (layout : Layout l s.mem) (ok : Relocation.Admitted l s.mem (Queue.literal l s ^^^ 1)
      (ns.getLastD SAT_NONE) node w.start w.width slot) (a : RupCheck.Assignment) :
    let moved := relocate l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next w.slot w.start slot
    let after := moved.setIfInBounds (l.remap_at + w.clause).toNat nextCursor
    RupCheck.SatisfiesClause a (clauseAt l after w.clause) ↔ RupCheck.SatisfiesClause a (clauseAt l s.mem w.clause) := by
  intro moved after
  have k : w.slot = node &&& 1 := atNode.read ▸ rfl
  have cap := index_bound atNode
  obtain ⟨hstart, hwidth, _⟩ := watch_words atNode.physical atNode.read
  have hs : s.mem.getD (l.starts_at.toNat + w.clause.toNat) 0 = w.start := by simp [Array.getD_eq_getD_getElem?, hstart]
  have hw : s.mem.getD (l.lengths_at.toNat + w.clause.toNat) 0 = w.width := by simp [Array.getD_eq_getD_getElem?, hwidth]
  have store := layout.regions.store
  have heads := layout.regions.heads
  have links := layout.regions.links
  have blocks := layout.regions.blocks
  have scratch := layout.scratch
  have encoded := cursor_addr atNode layout
  have keep (q : Nat) (hq : q < l.store_at.toNat + l.store_cap.toNat) :
      after.getD q 0 = moved.getD q 0 := by
    have diff : (l.remap_at + w.clause).toNat ≠ q := by rw [encoded]; omega
    simp only [after, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne diff]
  have header (q : Nat) (hq : q < l.store_at.toNat) : after.getD q 0 = s.mem.getD q 0 := by
    rw [keep _ (by omega)]
    simpa only [moved,k] using before_store _ _ _ _ _ _ _ _ _ layout.regions ok q hq
  have first := layout.starts
  have lengths := layout.lengths
  have room : l.store_at.toNat + w.start.toNat + w.width.toNat ≤ 2^32 := by
    have stored := ok.clause; have word := l.watch_head_at.toNat_lt; omega
  rw [decode ((header _ (by omega)).trans hs) ((header _ (by omega)).trans hw) room,
    decode hs hw room]
  have words (i : UInt32) (hi : i.toNat < w.width.toNat) : literal l after w.start i = literal l moved w.start i := by
    simp only [literal, slotAddr room hi]
    apply keep; have stored := ok.clause; omega
  have trigger : literal l s.mem w.start (node &&& 1) = Queue.literal l s ^^^ 1 := by
    rw [← k]; exact atNode.clause.trigger
  have core := satisfies_iff _ _ _ _ _ w.next _ _ _ layout.regions ok trigger
    (fun lit => RupCheck.Holds a (SATModel.literal lit))
  change (∃ i : UInt32, i.toNat < w.width.toNat ∧ RupCheck.Holds a (SATModel.literal
    (literal l (relocate l s.mem _ _ node w.next (node &&& 1) _ slot) w.start i))) ↔ _ at core
  rw [← k] at core
  constructor
  · rintro ⟨i,hi,h⟩
    exact core.mp ⟨i,hi, (words i hi) ▸ h⟩
  · intro old
    obtain ⟨i,hi,h⟩ := core.mpr old
    exact ⟨i,hi, by rw [words i hi]; exact h⟩

/-- At the first blocker miss, a returning move chooses the first available
suffix slot. The cursor update preserves the decoded clause under every
Boolean valuation. The real queue continues at the original successor with
the predecessor it had before the move. -/
theorem replacement {l s circ ns node w fuel out left cursor}
    (atNode : Reached l s circ ns node w) (layout : Layout l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    let after := out.setIfInBounds (l.remap_at + w.clause).toNat cursor
    (∃ slot t, (visits w.width w.cursor (w.width-2).toNat).find? (fun e => available l s.mem w.start e.1) = some (slot,t) ∧
      out = relocate l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next w.slot w.start slot ∧
      left = UInt32.ofNat t ∧ cursor = advance w.width slot ∧ available l s.mem w.start slot = true ∧
      after[l.remap_at.toNat + w.clause.toNat]? = some cursor) ∧
    (∀ a, RupCheck.SatisfiesClause a (clauseAt l after w.clause) ↔ RupCheck.SatisfiesClause a (clauseAt l s.mem w.clause)) ∧
    Queue.watchList l circ s (fuel+1+ns.length) = sat_propagate.loop2 l after SAT_NONE
      (s.visits+ns.length.toUInt32+1) (s.hits+ns.length.toUInt32) circ (Queue.literal l s ^^^ 1)
      (ns.getLastD SAT_NONE) w.next fuel := by
  intro after
  obtain ⟨slot,t,first,arena,remaining,finish⟩ := moved_result ran
  have size : out.size = s.mem.size := by rw [arena]; unfold relocate; split <;> simp
  have bound : l.remap_at.toNat + w.clause.toNat < out.size := by
    have cap := index_bound atNode
    have room := layout.cursors.1
    omega
  have eligible := List.find?_some first
  refine ⟨⟨slot,t,first,arena,remaining,finish,eligible, ?_⟩, ?_, ?_⟩
  · simp [after, cursor_addr atNode layout, bound]
  · have member := List.mem_of_find?_eq_some first
    obtain ⟨lo,hi⟩ : 2 ≤ slot ∧ slot < w.width := by
      rcases atNode.policy with two | ⟨lo,hi⟩
      · simp [two,visits] at member
      · exact visits_inside _ _ _ lo hi _ _ member
    intro a
    simpa only [after,arena] using clause_after (nextCursor := cursor) atNode layout (admitted atNode lo hi) a
  · obtain ⟨live,walked⟩ := arrive atNode (fuel+1)
    rw [walked, sat_propagate.loop2]
    have rd := atNode.read
    have miss := atNode.miss
    subst w
    simp [readWatch] at ran miss
    simp [after,readWatch,live,sat_lit_true,miss,ran]

end Oak.SATPropagation.WatchReplacement
