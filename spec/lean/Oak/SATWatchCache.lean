import Oak.SATActivePropagation

/-! The blocker used by the production miss path is the opposite watched
literal. Relocation updates that cache for every node whose opposite changes. -/
namespace Oak.SATPropagation.WatchCache

open Oak WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics FirstWatchMiss

abbrev owner (n : UInt32) := n >>> (1 : UInt32)
abbrev oppositeSlot (n : UInt32) := 1 - (n &&& 1)

def cached (l : SatLayout) (m : Array UInt32) (n : UInt32) :=
  m.getD (l.watch_block_at + n).toNat 0

def opposite (l : SatLayout) (m : Array UInt32) (n : UInt32) :=
  m.getD (l.store_at.toNat + ActiveDB.start l m (owner n) + (oppositeSlot n).toNat) 0

def Watched (l : SatLayout) (m : Array UInt32) (n : UInt32) : Prop :=
  (owner n).toNat < ActiveDB.count l m ∧ 2 ≤ ActiveDB.width l m (owner n)

/-- Unit and empty clauses have no installed pair of watches. -/
def Exact (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ n, Watched l m n → cached l m n = opposite l m n

private theorem index (n : UInt32) : (owner n).toNat = n.toNat / 2 := by
  simp only [owner, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem parity (n : UInt32) : (n &&& 1).toNat = n.toNat % 2 := by
  simp [UInt32.toNat_and]

private theorem otherIndex (n : UInt32) : (oppositeSlot n).toNat = 1 - n.toNat % 2 := by
  rw [oppositeSlot,UInt32.toNat_sub_of_le _ _ UInt32.and_le_right,parity]; rfl

private theorem low (n : UInt32) : (oppositeSlot n).toNat ≤ 1 := by rw [otherIndex]; omega

private theorem sibling_owner (n : UInt32) : owner (n ^^^ 1) = owner n := by
  apply UInt32.toNat_inj.mp
  rw [index,index,UInt32.toNat_xor,UInt32.toNat_one]
  change (n.toNat ^^^ 1) / 2^1 = n.toNat / 2^1
  rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]; simp [Nat.shiftRight_eq_div_pow]

private theorem sibling_iff (q n : UInt32) (same : owner q = owner n) :
    oppositeSlot q = n &&& 1 ↔ q = n ^^^ 1 := by
  have high := congrArg UInt32.toNat (same.trans (sibling_owner n).symm)
  rw [index,index] at high
  have odd : ((n.toNat ^^^ 1) % 2 = 1) ↔ n.toNat % 2 ≠ 1 := by
    simp
  have flip : (n ^^^ 1).toNat % 2 = 1 - n.toNat % 2 := by
    rw [UInt32.toNat_xor,UInt32.toNat_one]; omega
  rw [← UInt32.toNat_inj, ← UInt32.toNat_inj (a := q), otherIndex,parity]
  omega

private theorem boundedNode {l m q} (db : ActiveDB.RepresentedDB l m) (active : Watched l m q) :
    q.toNat < 2*l.clause_cap.toNat := by
  have h := active.1
  have cap := db.bounded
  change (q >>> (1 : UInt32)).toNat < _ at h
  simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h
  change q.toNat / 2 < _ at h
  omega

/-- At a later visit to any watched active row, the global invariant supplies
the cache equality consumed by `WatchVisit.Semantics.Represented`. -/
theorem Exact.read {l m n circ w} (h : Exact l m) (db : ActiveDB.RepresentedDB l m)
    (watched : Watched l m n) (physical : Physical l m n circ) (read : readWatch l m circ n = w) :
    literal l m w.start (1 - w.slot) = w.other := by
  obtain ⟨first,_,_,_,_⟩ := watch_words physical read
  have c : w.clause = owner n := read ▸ rfl
  have k : w.slot = n &&& 1 := read ▸ rfl
  have b : w.other = cached l m n := read ▸ rfl
  have hs : ActiveDB.start l m (owner n) = w.start.toNat := by
    rw [← c]; simp [ActiveDB.start, Array.getD_eq_getD_getElem?, first]
  have cap := physical.store.2
  have fit := db.store _ watched.1
  have wide := watched.2
  have idx := low n
  rw [hs] at fit
  rw [b, h n watched, k]
  unfold literal opposite
  rw [hs]
  simp only [UInt32.toNat_add, Nat.mod_eq_of_lt (show l.store_at.toNat + w.start.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show l.store_at.toNat + w.start.toNat + (oppositeSlot n).toNat < 2^32 by omega)]

/-- The concrete change after both the replacement scan and the cursor
store. All allocated blocker words are accounted for, including unused ones;
opposite slots are read only for active rows containing at least two words. -/
structure Update (l : SatLayout) (before after : Array UInt32) (node candidate : UInt32) : Prop where
  headers : ActiveDB.Headers l before after
  cache : ∀ q : UInt32, q.toNat < 2*l.clause_cap.toNat →
    cached l after q = if q = node ^^^ 1 then candidate else cached l before q
  words : ∀ q, Watched l before q →
    opposite l after q = if q = node ^^^ 1 then candidate else opposite l before q

/-- The sibling is repaired even if its original blocker was stale. Every
other active node retains exactly its previous agreement or disagreement. -/
theorem Update.agreement {l m out node candidate} (u : Update l m out node candidate)
    (db : ActiveDB.RepresentedDB l m) {q} (h : Watched l m q) :
    cached l out q = opposite l out q ↔ q = node ^^^ 1 ∨ cached l m q = opposite l m q := by
  rw [u.cache q (boundedNode db h), u.words q h]
  by_cases eq : q = node ^^^ 1 <;> simp [eq]

theorem Update.preserves {l m out node candidate} (u : Update l m out node candidate)
    (db : ActiveDB.RepresentedDB l m)
    (before : ∀ q, Watched l m q → q ≠ node ^^^ 1 → cached l m q = opposite l m q) :
    Exact l out := by
  intro q active
  obtain ⟨live,width⟩ := active
  rw [u.headers.count_eq] at live
  rw [u.headers.widths _ live] at width
  have h : Watched l m q := ⟨live,width⟩
  apply (u.agreement db h).2
  by_cases same : q = node ^^^ 1
  · exact .inl same
  · exact .inr (before q h same)

/-- A successful extracted scan selects a candidate and establishes the
whole-cache update, including the cursor publication that precedes the next
watch visit. Headers come from the active database representation. -/
theorem replacement {l s circ ns node w fuel out left cursor}
    (atNode : Reached l s circ ns node w) (layout : ActiveDB.Layout l s.mem)
    (db : ActiveDB.RepresentedDB l s.mem) (live : w.clause.toNat < ActiveDB.count l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    let after := out.setIfInBounds (l.remap_at + w.clause).toNat cursor
    ∃ slot t, (visits w.width w.cursor (w.width-2).toNat).find? (fun e => available l s.mem w.start e.1) = some (slot,t) ∧
      Update l s.mem after node (literal l s.mem w.start slot) := by
  intro after
  obtain ⟨⟨slot,t,first,arena,_,_,_,_⟩,_,_⟩ := WatchReplacement.replacement atNode layout.toLayout ran
  have member := List.mem_of_find?_eq_some first
  have bound : 2 ≤ slot ∧ slot < w.width := by
    rcases atNode.policy with two | ⟨lo,hi⟩
    · simp [two,visits] at member
    · exact visits_inside _ _ _ lo hi _ _ member
  have ok := WatchReplacement.admitted atNode bound.1 bound.2
  have hdr := (ActiveDB.replacement atNode layout db live ran).1
  have sel : w.slot = node &&& 1 := atNode.read ▸ rfl
  have clause : w.clause = owner node := atNode.read ▸ rfl
  rw [sel] at arena
  have start : ActiveDB.start l s.mem w.clause = w.start.toNat := by
    obtain ⟨h,_,_⟩ := watch_words atNode.physical atNode.read
    simp [ActiveDB.start, Array.getD_eq_getD_getElem?, h]
  have width : ActiveDB.width l s.mem w.clause = w.width.toNat := by
    obtain ⟨_,h,_⟩ := watch_words atNode.physical atNode.read
    simp [ActiveDB.width, Array.getD_eq_getD_getElem?, h]
  have stores := layout.regions.store
  have heads := layout.regions.heads
  have links := layout.regions.links
  have blocks := layout.regions.blocks
  have scratch := layout.scratch
  have addr := WatchReplacement.cursor_addr atNode layout.toLayout
  have frame (q : Nat) (hq : q < l.learnt_at.toNat) : after.getD q 0 = out.getD q 0 := by
    have ne : (l.remap_at + w.clause).toNat ≠ q := by rw [addr]; omega
    simp only [after,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne ne]
  refine ⟨slot,t,first,hdr,?_,?_⟩
  · intro q hq
    have room := l.learnt_at.toNat_lt
    have address : (l.watch_block_at+q).toNat = l.watch_block_at.toNat+q.toNat := by
      rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]
    unfold cached
    rw [frame _ (by rw [address]; omega),arena]
    exact blocker_words _ _ _ _ _ _ _ _ _ layout.regions ok q hq
  · intro q hq
    have fit := db.store _ hq.1
    have before := low q
    have wide := hq.2
    let pos := ActiveDB.start l s.mem (owner q) + (oppositeSlot q).toNat
    have inside : pos < l.store_cap.toNat := by dsimp [pos]; omega
    unfold opposite
    rw [hdr.starts _ hq.1]
    have result := store_words _ _ _ _ _ w.next _ _ _ layout.regions ok pos inside
    simp only [Nat.add_assoc]
    change after.getD (l.store_at.toNat + pos) 0 = if q = node ^^^ 1 then literal l s.mem w.start slot else s.mem.getD (l.store_at.toNat + pos) 0
    rw [frame _ (by omega),arena,result]
    have k : (node &&& 1).toNat ≤ 1 := UInt32.le_iff_toNat_le.mp UInt32.and_le_right
    have suffix := ok.suffix
    have last := ok.inside
    by_cases same : owner q = w.clause
    · have sEq : pos = w.start.toNat + (oppositeSlot q).toNat := by simp [pos,same,start]
      rw [sEq]
      simp only [Nat.add_left_cancel_iff,UInt32.toNat_inj]
      have noSuffix : oppositeSlot q ≠ slot := by intro h; rw [h] at before; omega
      simp only [if_neg noSuffix, sibling_iff q node (same.trans clause)]
    · have dis := db.disjoint _ _ hq.1 live same
      rw [start,width] at dis
      have apart : pos < w.start.toNat ∨ w.start.toNat + w.width.toNat ≤ pos := by dsimp [pos]; omega
      have notSibling : q ≠ node ^^^ 1 := fun h => same (h ▸ (sibling_owner node).trans clause.symm)
      rw [if_neg notSibling]
      simp (disch := omega) only [if_neg]

/-- An exact cache on entry remains exact across the extracted successful
move, for every active row with two watches. -/
theorem replacement_preserves {l s circ ns node w fuel out left cursor}
    (atNode : Reached l s circ ns node w) (layout : ActiveDB.Layout l s.mem)
    (db : ActiveDB.RepresentedDB l s.mem) (live : w.clause.toNat < ActiveDB.count l s.mem)
    (before : Exact l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    Exact l (out.setIfInBounds (l.remap_at + w.clause).toNat cursor) := by
  obtain ⟨_,_,_,update⟩ := replacement atNode layout db live ran
  exact update.preserves db (fun q watched _ => before q watched)

end Oak.SATPropagation.WatchCache
