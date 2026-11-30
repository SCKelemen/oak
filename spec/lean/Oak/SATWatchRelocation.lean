import Oak.SATWatchSearch

/-! Literal-store and blocker-table semantics of a successful production watch move.
The inequalities use natural addresses so the allocated regions cannot overlap
or be reached through a wrapped UInt32 sum. -/

namespace Oak.SATPropagation.WatchSearch

namespace Relocation

/-- The four consecutive regions used by `sat_layout`. Padding is allowed. -/
structure Regions (l : SatLayout) (m : Array UInt32) : Prop where
  store : l.store_at.toNat + l.store_cap.toNat ≤ l.watch_head_at.toNat
  heads : l.watch_head_at.toNat + 2 * (l.vars.toNat + 1) ≤ l.watch_next_at.toNat
  links : l.watch_next_at.toNat + 2 * l.clause_cap.toNat ≤ l.watch_block_at.toNat
  blocks : l.watch_block_at.toNat + 2 * l.clause_cap.toNat ≤ l.learnt_at.toNat
  allocated : l.learnt_at.toNat ≤ m.size

/-- The clause lies in the store, the replacement is in its unwatched suffix,
and the literal and node indices used by the relocation belong to their tables. -/
structure Admitted (l : SatLayout) (m : Array UInt32) (f prev node start width j : UInt32) : Prop where
  clause : start.toNat + width.toNat ≤ l.store_cap.toNat
  suffix : 2 ≤ j.toNat
  inside : j.toNat < width.toNat
  oldHead : f.toNat < 2 * (l.vars.toNat + 1)
  newHead : (literal l m start j).toNat < 2 * (l.vars.toNat + 1)
  currentNode : node.toNat < 2 * l.clause_cap.toNat
  siblingNode : (node ^^^ 1).toNat < 2 * l.clause_cap.toNat
  predecessor : prev ≠ SAT_NONE → prev.toNat < 2 * l.clause_cap.toNat

private theorem addAddr (a b : UInt32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem storeAddr (l : SatLayout) (start k : UInt32)
    (h : l.store_at.toNat + start.toNat + k.toNat < 2 ^ 32) :
    (l.store_at + start + k).toNat = l.store_at.toNat + start.toNat + k.toNat := by
  have first := addAddr l.store_at start (by omega)
  rw [addAddr _ _ (by rw [first]; omega), first]

private theorem readWrite (m : Array UInt32) (i q : Nat) (v : UInt32) (room : i < m.size) :
    (m.setIfInBounds i v).getD q 0 = if q = i then v else m.getD q 0 := by
  by_cases same : q = i
  · subst q; simp [room, Array.getD_eq_getD_getElem?]
  · simp [same, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm same)]

private theorem readAway (m : Array UInt32) {i q : Nat} {v : UInt32} (different : i ≠ q) :
    (m.setIfInBounds i v).getD q 0 = m.getD q 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne different]

private theorem slotBound (node : UInt32) : (node &&& 1).toNat ≤ 1 :=
  UInt32.le_iff_toNat_le.mp UInt32.and_le_right

private theorem differentNode (node : UInt32) : node ≠ node ^^^ 1 := by
  intro eq
  have low := congrArg (fun n : UInt32 => n.toBitVec.getLsbD 0) eq
  simp at low

/-- Outside the head and link regions only three writes can affect a read.
The unlink site depends on whether the predecessor is the list-head sentinel. -/
private theorem readRelocated (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (layout : Regions l m) (ok : Admitted l m f prev node start width j) (q : Nat)
    (outside : q < l.watch_head_at.toNat ∨ l.watch_block_at.toNat ≤ q) :
    (relocate l m f prev node next (node &&& 1) start j).getD q 0 =
      if q = l.watch_block_at.toNat + (node ^^^ 1).toNat then literal l m start j
      else if q = l.store_at.toNat + start.toNat + (node &&& 1).toNat then literal l m start j
      else if q = l.store_at.toNat + start.toNat + j.toNat then f
      else m.getD q 0 := by
  obtain ⟨store, heads, links, blocks, allocated⟩ := layout
  obtain ⟨clause, suffix, inside, oldHead, newHead, currentNode, siblingNode, predecessor⟩ := ok
  have word := l.learnt_at.toNat_lt
  have watched := slotBound node
  have dest := addAddr l.watch_head_at (literal l m start j) (by omega)
  have current := addAddr l.watch_next_at node (by omega)
  have sibling := addAddr l.watch_block_at (node ^^^ 1) (by omega)
  have source := storeAddr l start (node &&& 1) (by omega)
  have pick := storeAddr l start j (by omega)
  have hd : (l.watch_head_at + literal l m start j).toNat ≠ q := by rw [dest]; omega
  have hn : (l.watch_next_at + node).toNat ≠ q := by rw [current]; omega
  let core := ((m.setIfInBounds (l.store_at + start + j).toNat f).setIfInBounds
    (l.store_at + start + (node &&& 1)).toNat (literal l m start j)).setIfInBounds
    (l.watch_block_at + (node ^^^ 1)).toNat (literal l m start j)
  have kept : (relocate l m f prev node next (node &&& 1) start j).getD q 0 = core.getD q 0 := by
    by_cases head : prev = SAT_NONE
    · have old := addAddr l.watch_head_at f (by omega)
      have hu : (l.watch_head_at + f).toNat ≠ q := by rw [old]; omega
      simp only [relocate, head, BEq.rfl, if_true, readAway _ hd, readAway _ hn, readAway _ hu, core]
    · have previous := predecessor head
      have old := addAddr l.watch_next_at prev (by omega)
      have hu : (l.watch_next_at + prev).toNat ≠ q := by rw [old]; omega
      simp only [relocate, beq_eq_false_iff_ne.mpr head, Bool.false_eq_true, if_false,
        readAway _ hd, readAway _ hn, readAway _ hu, core]
  rw [kept]
  simp only [core, sibling, source, pick]
  rw [readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega),
    readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega), readWrite _ _ _ _ (by omega)]

/-- Both clause descriptor tables precede the store in the production layout.
Relocation preserves all words in that lower part of the arena. -/
theorem before_store (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (regions : Regions l m) (ok : Admitted l m f prev node start width j) (q : Nat) (low : q < l.store_at.toNat) :
    (relocate l m f prev node next (node &&& 1) start j).getD q 0 = m.getD q 0 := by
  have store := regions.store
  have heads := regions.heads
  have links := regions.links
  rw [readRelocated _ _ _ _ _ _ _ _ _ regions ok _ (.inl (by omega))]
  repeat' first | split | rfl | omega

/-- Relocation never writes past the blocker table. In particular all state
and cursor words at or above the start of learnt scratch survive the move. -/
theorem after_block_table {l m f prev node next start width j} (regions : Regions l m)
    (ok : Admitted l m f prev node start width j) {q : Nat} (high : l.watch_block_at.toNat + 2*l.clause_cap.toNat ≤ q) :
    (relocate l m f prev node next (node &&& 1) start j).getD q 0 = m.getD q 0 := by
  have store := regions.store
  have heads := regions.heads
  have links := regions.links
  have blocks := regions.blocks
  have sibling := ok.siblingNode
  have clause := ok.clause
  have inside := ok.inside
  have suffix := ok.suffix
  have watched := slotBound node
  rw [readRelocated _ _ _ _ _ _ _ _ _ regions ok _ (.inr (by omega))]
  simp (disch := omega) only [if_neg]

theorem after_blockers {l m f prev node next start width j} (regions : Regions l m)
    (ok : Admitted l m f prev node start width j) {q : Nat} (high : l.learnt_at.toNat ≤ q) :
    (relocate l m f prev node next (node &&& 1) start j).getD q 0 = m.getD q 0 := by
  have store := regions.store
  have heads := regions.heads
  have links := regions.links
  have blocks := regions.blocks
  have sibling := ok.siblingNode
  have clause := ok.clause
  have inside := ok.inside
  have suffix := ok.suffix
  have watched := slotBound node
  rw [readRelocated _ _ _ _ _ _ _ _ _ regions ok _ (.inr (by omega))]
  simp (disch := omega) only [if_neg]

/-- Every word of the literal store is framed except the two positions in
the selected clause. This includes the entire contents of disjoint clauses. -/
theorem store_words (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (layout : Regions l m) (ok : Admitted l m f prev node start width j)
    (i : Nat) (hi : i < l.store_cap.toNat) :
    (relocate l m f prev node next (node &&& 1) start j).getD (l.store_at.toNat + i) 0 =
      if i = start.toNat + (node &&& 1).toNat then literal l m start j
      else if i = start.toNat + j.toNat then f else m.getD (l.store_at.toNat + i) 0 := by
  have store := layout.store
  have heads := layout.heads
  have links := layout.links
  have disjoint : l.store_at.toNat + i ≠ l.watch_block_at.toNat + (node ^^^ 1).toNat := by omega
  rw [readRelocated l m f prev node next start width j layout ok _ (Or.inl (by omega))]
  simp only [Nat.add_assoc, Nat.add_left_cancel_iff, if_neg disjoint]

/-- The sibling receives the replacement literal. Every other blocker entry,
including those for other clauses, retains its original value. -/
theorem blocker_words (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (layout : Regions l m) (ok : Admitted l m f prev node start width j)
    (i : UInt32) (hi : i.toNat < 2 * l.clause_cap.toNat) :
    (relocate l m f prev node next (node &&& 1) start j).getD (l.watch_block_at + i).toNat 0 =
      if i = node ^^^ 1 then literal l m start j else m.getD (l.watch_block_at + i).toNat 0 := by
  have store := layout.store
  have heads := layout.heads
  have links := layout.links
  have blocks := layout.blocks
  have word := l.learnt_at.toNat_lt
  have clause := ok.clause
  have inside := ok.inside
  have suffix := ok.suffix
  have watched := slotBound node
  rw [addAddr _ _ (by omega), readRelocated l m f prev node next start width j layout ok _ (Or.inr (by omega))]
  simp (disch := omega) only [Nat.add_left_cancel_iff, UInt32.toNat_inj, if_neg]

/-- The permutation of clause positions performed by a relocation. -/
def swapSlot (k j i : UInt32) : UInt32 := if i = k then j else if i = j then k else i

/-- The original watched word must agree with the triggering literal. Under
this representation invariant the complete clause is exactly a transposition. -/
theorem clause_swap (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (layout : Regions l m) (ok : Admitted l m f prev node start width j)
    (trigger : literal l m start (node &&& 1) = f) (i : UInt32) (hi : i.toNat < width.toNat) :
    literal l (relocate l m f prev node next (node &&& 1) start j) start i =
      literal l m start (swapSlot (node &&& 1) j i) := by
  have bound := layout.store
  have word := l.watch_head_at.toNat_lt
  have clause := ok.clause
  have addr := storeAddr l start i (by omega)
  have read := store_words l m f prev node next start width j layout ok (start.toNat + i.toNat) (by omega)
  rw [← Nat.add_assoc, ← addr] at read
  change (relocate l m f prev node next (node &&& 1) start j).getD _ 0 = _
  rw [read, ← trigger]
  simp only [Nat.add_left_cancel_iff, UInt32.toNat_inj]
  unfold swapSlot
  split
  · rfl
  · split <;> rfl

private theorem swapSlot_twice (k j i : UInt32) : swapSlot k j (swapSlot k j i) = i := by
  by_cases first : i = k
  · subst i
    by_cases same : j = k <;> simp [swapSlot, same]
  · by_cases second : i = j
    · subst i; simp [swapSlot, first]
    · simp [swapSlot, first, second]

/-- The clause has the same truth value under every literal valuation,
including clauses with repeated literals. -/
theorem satisfies_iff (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (layout : Regions l m) (ok : Admitted l m f prev node start width j)
    (trigger : literal l m start (node &&& 1) = f) (satisfies : UInt32 → Prop) :
    let out := relocate l m f prev node next (node &&& 1) start j
    (∃ i : UInt32, i.toNat < width.toNat ∧ satisfies (literal l out start i)) ↔
      ∃ i : UInt32, i.toNat < width.toNat ∧ satisfies (literal l m start i) := by
  have stays (i : UInt32) (hi : i.toNat < width.toNat) : (swapSlot (node &&& 1) j i).toNat < width.toNat := by
    have watched := slotBound node
    have lo := ok.suffix
    have inside := ok.inside
    unfold swapSlot
    split <;> (first | assumption | split <;> omega)
  constructor
  · rintro ⟨i, hi, truth⟩
    exact ⟨_, stays i hi, (clause_swap l m f prev node next start width j layout ok trigger i hi) ▸ truth⟩
  · rintro ⟨i, hi, truth⟩
    refine ⟨_, stays i hi, ?_⟩
    rwa [clause_swap l m f prev node next start width j layout ok trigger _ (stays i hi), swapSlot_twice]

/-- Given the moved node's original cache, *both* post-move caches name their
opposite watched literal. The sibling's previous cache may contain any value. -/
theorem blockers_agree (l : SatLayout) (m : Array UInt32) (f prev node next start width j : UInt32)
    (layout : Regions l m) (ok : Admitted l m f prev node start width j)
    (trigger : literal l m start (node &&& 1) = f)
    (cached : m.getD (l.watch_block_at + node).toNat 0 = literal l m start (1 - (node &&& 1))) :
    let out := relocate l m f prev node next (node &&& 1) start j
    out.getD (l.watch_block_at + node).toNat 0 = literal l out start (1 - (node &&& 1)) ∧
    out.getD (l.watch_block_at + (node ^^^ 1)).toNat 0 = literal l out start (node &&& 1) := by
  have watched := slotBound node
  have comp : (1 - (node &&& 1)).toNat = 1 - (node &&& 1).toNat := by
    rw [UInt32.toNat_sub_of_le _ _ UInt32.and_le_right]; rfl
  have lo := ok.suffix
  have hi := ok.inside
  have different : 1 - (node &&& 1) ≠ node &&& 1 := by
    intro h; have := congrArg UInt32.toNat h; omega
  have beforeSuffix : 1 - (node &&& 1) ≠ j := by
    intro h; have := congrArg UInt32.toNat h; omega
  have blocker := blocker_words l m f prev node next start width j layout ok
  have clause := clause_swap l m f prev node next start width j layout ok trigger
  constructor
  · rw [blocker node ok.currentNode, if_neg (differentNode node), cached, clause _ (by omega)]
    simp [swapSlot, different, beforeSuffix]
  · rw [blocker _ ok.siblingNode, clause _ (by omega)]
    simp [swapSlot]

end Relocation
end Oak.SATPropagation.WatchSearch
