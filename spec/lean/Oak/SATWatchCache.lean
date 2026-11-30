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

theorem index (n : UInt32) : (owner n).toNat = n.toNat / 2 := by
  simp only [owner, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem parity (n : UInt32) : (n &&& 1).toNat = n.toNat % 2 := by
  simp [UInt32.toNat_and]

theorem otherIndex (n : UInt32) : (oppositeSlot n).toNat = 1 - n.toNat % 2 := by
  rw [oppositeSlot,UInt32.toNat_sub_of_le _ _ UInt32.and_le_right,parity]; rfl

private theorem low (n : UInt32) : (oppositeSlot n).toNat ≤ 1 := by rw [otherIndex]; omega

theorem sibling_owner (n : UInt32) : owner (n ^^^ 1) = owner n := by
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

theorem boundedNode {l m q} (db : ActiveDB.RepresentedDB l m) (active : Watched l m q) :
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

/-- A production enqueue frames the complete blocker table and the opposite
slot of each active paired watch. This also applies when the input cache has
an error: enqueue cannot create or repair one. -/
theorem enqueue_frame {l m out word reason fuel} (layout : ActiveDB.Layout l m)
    (db : ActiveDB.RepresentedDB l m) (room : SATEnqueue.Ready l m word)
    (ran : sat_enqueue l m word reason fuel = some ((),out)) :
    ActiveDB.Headers l m out ∧
      (∀ q : UInt32, q.toNat < 2*l.clause_cap.toNat → cached l out q = cached l m q) ∧
      (∀ q, Watched l m q → opposite l out q = opposite l m q) := by
  have hdr := (ActiveDB.enqueue_frame layout db room ran).1
  have enq := SATEnqueue.of_run room ran
  obtain ⟨varOk,trailRoom,al,lr,rt,_,_,_⟩ := room
  have ts := layout.trailStarts
  have starts := layout.starts
  have store := layout.regions.store
  have heads := layout.regions.heads
  have links := layout.regions.links
  have blocks := layout.regions.blocks
  have scratch := layout.scratch
  have state := layout.state
  have signedBefore := layout.blocksSigned
  have signedEnd := layout.signedRemap
  have frame (q : Nat) (below : l.trail_at.toNat+l.vars.toNat ≤ q) (above : q < l.literal_state_at.toNat) :
      out.getD q 0 = m.getD q 0 := by
    have cache := SignedLookup.protectedCells varOk (Or.inl above)
    have words := enq.frame q (by dsimp [SATEnqueue.assignSlot]; omega) (by dsimp [SATEnqueue.levelSlot]; omega)
      (by dsimp [SATEnqueue.reasonSlot]; omega) (by dsimp [SATEnqueue.trailSlot]; omega)
      (by change q ≠ l.state_at.toNat+3; omega) cache.1 cache.2
    simp only [Array.getD_eq_getD_getElem?,words]
  refine ⟨hdr,?_,?_⟩
  · intro q hq
    unfold cached
    have word := l.learnt_at.toNat_lt
    rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]
    exact frame _ (by omega) (by omega)
  · intro q ⟨live,wide⟩
    unfold opposite
    rw [hdr.starts _ live]
    have fit := db.store _ live
    have i := low q
    exact frame _ (by omega) (by omega)

theorem enqueue_exact_iff {l m out word reason fuel} (layout : ActiveDB.Layout l m)
    (db : ActiveDB.RepresentedDB l m) (room : SATEnqueue.Ready l m word)
    (ran : sat_enqueue l m word reason fuel = some ((),out)) : Exact l out ↔ Exact l m := by
  obtain ⟨hdr,cache,words⟩ := enqueue_frame layout db room ran
  have watched (q : UInt32) : Watched l out q ↔ Watched l m q := by
    unfold Watched; rw [hdr.count_eq]
    exact and_congr_right (fun h => by rw [hdr.widths _ h])
  constructor
  · intro all q h
    rw [← cache q (boundedNode db h),← words q h]
    exact all q ((watched q).2 h)
  · intro all q h
    have active := (watched q).1 h
    rw [cache q (boundedNode db active),words q active]
    exact all q active

/-- Arbitrarily many admitted unit enqueues and successful moves preserve
the global cache. The observed steps supply the watch execution hypotheses;
the initial layout and represented database are transported along the run. -/
theorem steps_preserve {l m out} (steps : ActiveDB.Steps l m out) (layout : ActiveDB.Layout l m)
    (db : ActiveDB.RepresentedDB l m) (before : Exact l m) : Exact l out := by
  induction steps with
  | nil => exact before
  | snoc steps step ih =>
    obtain ⟨layout',db',_⟩ := steps.preserves layout db
    cases step with
    | replacement atNode live ran =>
      exact replacement_preserves atNode layout' db' live ih ran
    | unit _ _ _ _ room ran => exact (enqueue_exact_iff layout' db' room ran).2 ih

/-- Installing a node frames every other allocated blocker entry and the
opposite slots of all active rows. A clause being added may start with two
uninitialized entries; each successful installation repairs its own. -/
structure Installation (l : SatLayout) (m out : Array UInt32) (node : UInt32) : Prop where
  headers : ActiveDB.Headers l m out
  cache : ∀ q : UInt32, q.toNat < 2*l.clause_cap.toNat →
    cached l out q = if q = node then opposite l m node else cached l m q
  words : ∀ q, Watched l m q → opposite l out q = opposite l m q

/-- The two installations used when adding a clause repair both its
entries from arbitrary initial words. Other active watches keep their prior
status. The intermediate headers transport the database bounds. -/
theorem Installation.pair {l m mid out a b} (first : Installation l m mid a)
    (second : Installation l mid out b) (db : ActiveDB.RepresentedDB l m)
    (before : ∀ q, Watched l m q → q ≠ a → q ≠ b → cached l m q = opposite l m q) :
    Exact l out := by
  have midDB := first.headers.transport db
  have active {x y} (hdr : ActiveDB.Headers l x y) (q : UInt32) (h : Watched l y q) :
      Watched l x q := by
    obtain ⟨live,width⟩ := h
    rw [hdr.count_eq] at live; rw [hdr.widths _ live] at width
    exact ⟨live,width⟩
  intro q h
  have hm := active second.headers q h
  have hi := active first.headers q hm
  rw [second.cache q (boundedNode midDB hm),second.words q hm]
  by_cases eq : q = b
  · simp [eq]
  · rw [if_neg eq,first.cache q (boundedNode db hi),first.words q hi]
    by_cases same : q = a
    · simp [same]
    · rw [if_neg same]; exact before q hi same eq

private theorem addAddr (a b : UInt32) (h : a.toNat + b.toNat < 2^32) :
    (a+b).toNat = a.toNat+b.toNat := by rw [UInt32.toNat_add,Nat.mod_eq_of_lt h]

private theorem placeAddr (a b i : UInt32) (h : a.toNat+b.toNat+i.toNat < 2^32) :
    (a+b+i).toNat = a.toNat+b.toNat+i.toNat := by
  have first := addAddr a b (by omega)
  rw [addAddr _ _ (by rw [first]; omega),first]

/-- The source reads its opposite after linking the node. Disjoint, bounded
tables ensure that these intermediate writes cannot change the row or either
literal. The new node is indexed by its actual two-slot encoding. -/
theorem install {l m out c k fuel} (layout : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m)
    (live : c.toNat < ActiveDB.count l m) (wide : 2 ≤ ActiveDB.width l m c) (side : k ≤ 1)
    (head : (literal l m (m.getD (l.starts_at+c).toNat 0) k).toNat < 2*(l.vars.toNat+1))
    (ran : sat_watch l m c k fuel = some ((),out)) : Installation l m out (2*c+k) := by
  let n := 2*c+k
  let start := m.getD (l.starts_at+c).toNat 0
  let lit := literal l m start k
  let first := if k = 0 then m.setIfInBounds (l.remap_at+c).toNat 2 else m
  let linked := (first.setIfInBounds (l.watch_next_at+n).toNat (first.getD (l.watch_head_at+lit).toNat 0)).setIfInBounds
    (l.watch_head_at+lit).toNat n
  have rep : out = linked.setIfInBounds (l.watch_block_at+n).toNat
      (linked.getD (l.store_at + linked.getD (l.starts_at+c).toNat 0 + (1-k)).toNat 0) := by
    by_cases eq : k = 0 <;>
      simpa [sat_watch,n,start,lit,literal,first,linked,eq] using ran.symm
  have st := layout.starts
  have len := layout.lengths
  have stores := layout.regions.store
  have heads := layout.regions.heads
  have links := layout.regions.links
  have blocks := layout.regions.blocks
  have scratch := layout.scratch
  have state := layout.state
  have room := layout.regions.allocated
  have hi := l.state_at.toNat_lt
  have cap := db.bounded
  have fit := db.store c live
  have hk : k.toNat ≤ 1 := UInt32.le_iff_toNat_le.mp side
  have startAddr := addAddr l.starts_at c (by omega)
  have startWord : start.toNat = ActiveDB.start l m c := by simp [start,ActiveDB.start,startAddr]
  have hLit : lit.toNat < 2*(l.vars.toNat+1) := head
  have num : n.toNat = 2*c.toNat+k.toNat := by
    dsimp only [n]
    simp only [UInt32.toNat_add,UInt32.toNat_mul,show (2:UInt32).toNat = 2 by rfl,
      Nat.mod_eq_of_lt (show 2*c.toNat < 2^32 by omega),Nat.mod_eq_of_lt (show 2*c.toNat+k.toNat < 2^32 by omega)]
  have slots : (1-k).toNat = 1-k.toNat := UInt32.toNat_sub_of_le _ _ side
  have idx : (oppositeSlot n).toNat = (1-k).toNat := by rw [otherIndex,slots,num]; omega
  have own : owner n = c := by apply UInt32.toNat_inj.mp; rw [index,num]; omega
  have cursor := addAddr l.remap_at c (by omega)
  have link := addAddr l.watch_next_at n (by omega)
  have dest := addAddr l.watch_head_at lit (by omega)
  have block := addAddr l.watch_block_at n (by omega)
  have unchanged (q : Nat) (region : q < l.watch_head_at.toNat ∨
      (l.watch_block_at.toNat ≤ q ∧ q < l.learnt_at.toNat) ∨ q = l.state_at.toNat) :
      linked.getD q 0 = m.getD q 0 := by
    have a : (l.watch_next_at+n).toNat ≠ q := by rw [link]; omega
    have b : (l.watch_head_at+lit).toNat ≠ q := by rw [dest]; omega
    have d : (l.remap_at+c).toNat ≠ q := by rw [cursor]; omega
    by_cases eq : k = 0 <;>
      simp only [linked,first,eq,ite_true,ite_false,Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne a,Array.getElem?_setIfInBounds_ne b,Array.getElem?_setIfInBounds_ne d]
  have oppositeRead : linked.getD (l.store_at + linked.getD (l.starts_at+c).toNat 0 + (1-k)).toNat 0 =
      opposite l m n := by
    rw [unchanged (l.starts_at+c).toNat (.inl (by rw [startAddr]; omega))]
    change linked.getD (l.store_at+start+(1-k)).toNat 0 = _
    rw [placeAddr l.store_at start (1-k) (by omega), unchanged _ (.inl (by omega))]
    unfold opposite
    rw [own,idx,startWord]
  rw [oppositeRead] at rep
  have below (q : Nat) (hq : q < l.watch_head_at.toNat ∨ q = l.state_at.toNat) : out.getD q 0 = m.getD q 0 := by
    have ne : (l.watch_block_at+n).toNat ≠ q := by rw [block]; omega
    rw [rep]
    rw [show (linked.setIfInBounds (l.watch_block_at+n).toNat (opposite l m n)).getD q 0 = linked.getD q 0 by
      simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne ne]]
    exact unchanged q (hq.imp_right Or.inr)
  have hdr : ActiveDB.Headers l m out := by
    refine ⟨?_,?_,?_⟩
    · simp only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,below _ (.inr rfl)]
    · intro q hq; exact congrArg UInt32.toNat (below _ (.inl (by omega)))
    · intro q hq; exact congrArg UInt32.toNat (below _ (.inl (by omega)))
  refine ⟨hdr,?_,?_⟩
  · intro q hq
    change cached l out q = if q = n then _ else _
    unfold cached
    rw [rep]
    have aq := addAddr l.watch_block_at q (by omega)
    by_cases eq : q = n
    · subst q; simp [Array.getD_eq_getD_getElem?, block, show l.watch_block_at.toNat+n.toNat < linked.size by
        simp only [linked,Array.size_setIfInBounds]; by_cases h : k = 0 <;> simp [first,h] <;> omega]
      rfl
    · have ne : (l.watch_block_at+n).toNat ≠ (l.watch_block_at+q).toNat := by
        rw [aq,block]; exact fun h => eq (UInt32.toNat_inj.mp (Nat.add_left_cancel h).symm)
      rw [if_neg eq]
      simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne ne] using
        (unchanged _ (.inr (.inl (by rw [aq]; omega))))
  · intro q ⟨active,paired⟩
    unfold opposite
    rw [hdr.starts _ active]
    have bound := db.store _ active
    have i := low q
    exact below _ (.inl (by omega))

end Oak.SATPropagation.WatchCache
