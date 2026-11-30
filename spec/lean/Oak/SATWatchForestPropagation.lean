import Oak.SATWatchInstallLists

/-! Preservation of the complete physical watch forest during propagation. -/
namespace Oak.SATPropagation.WatchForestPropagation

open Oak WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics FirstWatchMiss WatchCache WatchInstallLists

def rekey (lists : UInt32 → List UInt32) (src dst node : UInt32) (rest : List UInt32) (f : UInt32) :=
  if f = dst then node :: lists f else if f = src then rest else lists f

private theorem cut_mem {n p xs ys} (cut : RemoveAt n p xs ys) : n ∈ xs := by
  cases cut <;> simp

theorem separate {l m installed lists} (old : State l m installed lists) {f g : UInt32}
    (vf : (Pointer.head f).valid l) (vg : (Pointer.head g).valid l) (ne : g ≠ f)
    {q} (atG : q ∈ lists g) : q ∉ lists f := by
  intro atF
  exact ne (((old.membership g vg q).1 atG).2.symm.trans ((old.membership f vf q).1 atF).2)

/-- Pure change of ownership keys: the located node's watched word switches
to a different literal, and its old occurrence moves to the new head. All
other installed nodes retain their keys. No prefix assignment is needed. -/
theorem moveState {l m after installed lists f dest node prev rest} (old : State l m installed lists)
    (vf : (Pointer.head f).valid l) (vd : (Pointer.head dest).valid l) (different : f ≠ dest)
    (cut : RemoveAt node prev (lists f) rest)
    (chains : ∀ g, (Pointer.head g).valid l → Represents l after g (rekey lists f dest node rest g))
    (active : ∀ q, installed q → Watched l after q)
    (words : ∀ q, installed q → watched l after q = if q = node then dest else watched l m q) :
    State l after installed (rekey lists f dest node rest) := by
  have seen := cut_mem cut
  have atSource := (old.membership _ vf _).mp seen
  have newContents := cut.contents (old.nodup _ vf)
  have absent (g) (valid : (Pointer.head g).valid l) (ne : g ≠ f) : node ∉ lists g :=
    fun h => separate old vf valid ne h seen
  refine ⟨active,?_,chains,?_,?_⟩
  · intro q hq; rw [words q hq]
    by_cases eq : q = node <;> simp only [eq,ite_true,ite_false]
    · exact vd
    · exact old.bounded q hq
  · intro g valid
    by_cases dst : g=dest
    · simp only [rekey,if_pos dst,List.nodup_cons]; exact ⟨absent g valid (fun h => different (h.symm.trans dst)),old.nodup g valid⟩
    · rw [rekey,if_neg dst]; split
      · exact newContents.1
      · exact old.nodup g valid
  · intro g valid q
    by_cases same : q=node
    · subst q; rw [and_iff_right atSource.1,words node atSource.1,if_pos rfl]
      by_cases dst : g=dest
      · simp [rekey,dst]
      · rw [rekey,if_neg dst]; by_cases src : g=f
        · simp [src,newContents.2.2,Ne.symm different]
        · simp [src,absent g valid src,Ne.symm dst]
    · have membership : q ∈ rekey lists f dest node rest g ↔ q ∈ lists g := by
        unfold rekey; split
        · simp [same]
        · split
          · rename_i eq; rw [eq,newContents.2.2]; simp [same]
          · rfl
      rw [membership,old.membership g valid]
      exact and_congr_right (fun hq => by rw [words q hq,if_neg same])

private theorem framePtrs {l m out f xs} (rep : Represents l m f xs) (vf : (Pointer.head f).valid l)
    (read : ∀ p : Pointer, p.valid l → p.read l out = p.read l m) : Represents l out f xs := by
  suffices links : ∀ ys, Chain l m SAT_NONE ys → Chain l out SAT_NONE ys from
    ⟨(read _ vf).trans rep.1,links xs rep.2⟩
  intro ys; induction ys with
  | nil => simp [Chain]
  | cons x xs ih =>
    rintro ⟨v,n,link,tail⟩
    exact ⟨v,n,(read _ v).trans link,ih tail⟩

/-- Any real enqueue leaves the complete forest and all ordered chains
unchanged, regardless of which clauses share the enqueued variable. -/
theorem enqueue {l m out installed lists word reason fuel} (old : State l m installed lists)
    (layout : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m) (room : SATEnqueue.Ready l m word)
    (ran : sat_enqueue l m word reason fuel = some ((),out)) : State l out installed lists := by
  obtain ⟨hdr,_,words⟩ := WatchCache.enqueue_frame layout db room ran
  apply old.frame
  · intro n hn
    obtain ⟨live,wide⟩ := old.active n hn
    unfold Watched; rw [hdr.count_eq,hdr.widths _ live]; exact ⟨live,wide⟩
  · intro n hn
    unfold watched; apply words
    unfold Watched; rw [sibling_owner]; exact old.active n hn
  · intro p valid
    have enq := SATEnqueue.of_run room ran
    obtain ⟨varOk,trailRoom,al,lr,rt,_,_,_⟩ := room
    have ts := layout.trailStarts; have starts := layout.starts
    have store := layout.regions.store; have heads := layout.regions.heads
    have links := layout.regions.links; have blocks := layout.regions.blocks
    have scratch := layout.scratch; have state := layout.state
    have inside : l.watch_head_at.toNat ≤ p.addr l ∧ p.addr l < l.watch_block_at.toNat := by
      cases p <;> simp only [Pointer.valid,Pointer.addr] at * <;> omega
    have signedBefore := layout.blocksSigned
    have outside : p.addr l < l.literal_state_at.toNat := by omega
    have cache := SignedLookup.protectedCells varOk (Or.inl outside)
    have fr := enq.frame (p.addr l) (by dsimp [SATEnqueue.assignSlot]; omega)
      (by dsimp [SATEnqueue.levelSlot]; omega) (by dsimp [SATEnqueue.reasonSlot]; omega)
      (by dsimp [SATEnqueue.trailSlot]; omega) (by change p.addr l ≠ l.state_at.toNat+3; omega) cache.1 cache.2
    simp only [Pointer.read, Array.getD_eq_getD_getElem?,fr]

/-- Finite sentinel-terminated physical lists are determined by their head.
A second walk of the same links cannot insert or omit any node. -/
theorem represents_unique {l m f a b} (ra : Represents l m f a) (rb : Represents l m f b) : a = b := by
  suffices unique : ∀ xs ys : List UInt32, Chain l m SAT_NONE xs → Chain l m SAT_NONE ys →
      xs.headD SAT_NONE = ys.headD SAT_NONE → xs = ys from unique a b ra.2 rb.2 (ra.1.symm.trans rb.1)
  intro xs; induction xs with
  | nil =>
    intro ys _ links h; cases ys with
    | nil => rfl
    | cons n ns => exact False.elim (links.2.1 h.symm)
  | cons x xs ih =>
    intro ys links other h; cases ys with
    | nil => exact False.elim (links.2.1 h)
    | cons y ys =>
      change x = y at h; subst y
      rw [ih _ links.2.2.2 other.2.2.2 (links.2.2.1.symm.trans other.2.2.1)]

private theorem prefix_cut {l m ns n tail} (chain : Chain l m SAT_NONE (ns ++ n :: tail)) :
    RemoveAt n (ns.getLastD SAT_NONE) (ns ++ n :: tail) (ns ++ tail) := by
  rcases List.eq_nil_or_concat ns with eq | ⟨pre,p,eq⟩
  · subst ns; exact RemoveAt.head tail
  · subst ns
    simp only [List.concat_eq_append,List.getLastD_concat,List.append_assoc,List.singleton_append] at chain ⊢
    have live := ((chain_append _ _ _ _ _).mp chain).2.2.1
    exact RemoveAt.after p live pre tail

/-- A physically reached successful move yields the exact removed occurrence,
its old successor, the new destination bucket, and the full ownership state
after the cursor write. The continuation of the extracted loop uses that
saved successor and keeps the predecessor of the moved node. -/
theorem replacement {l s circ ns node w fuel out left cursor installed lists}
    (old : State l s.mem installed lists) (atNode : Reached l s circ ns node w)
    (layout : ActiveDB.Layout l s.mem) (db : ActiveDB.RepresentedDB l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    let f := Queue.literal l s ^^^ 1
    let after := out.setIfInBounds (l.remap_at + w.clause).toNat cursor
    ∃ j t tail, (visits w.width w.cursor (w.width-2).toNat).find? (fun e => available l s.mem w.start e.1) = some (j,t) ∧
      lists f = ns ++ node :: tail ∧ w.next = tail.headD SAT_NONE ∧
      f ≠ literal l s.mem w.start j ∧ State l after installed (rekey lists f (literal l s.mem w.start j) node (ns++tail)) ∧
      Queue.watchList l circ s (fuel+1+ns.length) = sat_propagate.loop2 l after SAT_NONE
        (s.visits+ns.length.toUInt32+1) (s.hits+ns.length.toUInt32) circ f (ns.getLastD SAT_NONE) w.next fuel := by
  intro f after
  have vf : (Pointer.head f).valid l := atNode.headIndex
  obtain ⟨tail,reached⟩ := atNode.member
  have original := represents_unique (old.physical f vf) reached
  have cut := prefix_cut reached.2
  rw [← original] at cut
  have installedNode := ((old.membership f vf node).1 (cut_mem cut)).1
  have ownerNode : owner node = w.clause := atNode.read ▸ rfl
  have rowLive := (old.active node installedNode).1
  rw [ownerNode] at rowLive
  have saved : (Pointer.link node).read l s.mem = w.next := by
    have h := (watch_words atNode.physical atNode.read).2.2.1
    simp [Pointer.read,Pointer.addr,Array.getD_eq_getD_getElem?,h]
  have next := saved.symm.trans (((chain_append _ _ _ _ _).mp reached.2).2.2.2.1)
  obtain ⟨⟨j,t,first,arena,_,_,eligible,_⟩,_,resume⟩ := WatchReplacement.replacement atNode layout.toLayout ran
  obtain ⟨j',t',first',update⟩ := WatchCache.replacement atNode layout db rowLive ran
  have eq := Option.some.inj (first.symm.trans first')
  cases eq
  have member := List.mem_of_find?_eq_some first
  have bounds : 2 ≤ j ∧ j < w.width := by
    rcases atNode.policy with two | ⟨lo,hi⟩
    · simp [two,visits] at member
    · exact visits_inside _ _ _ lo hi _ _ member
  have ok := WatchReplacement.admitted atNode bounds.1 bounds.2
  have slot : w.slot = node &&& 1 := atNode.read ▸ rfl
  have kbound : w.slot.toNat ≤ 1 := slot ▸ UInt32.le_iff_toNat_le.mp UInt32.and_le_right
  have wide := UInt32.le_iff_toNat_le.mp bounds.1
  change 2 ≤ j.toNat at wide
  have last := UInt32.lt_iff_toNat_lt.mp bounds.2
  have inside : w.slot < w.width := UInt32.lt_iff_toNat_lt.mpr (by omega)
  have varBound := (atNode.clause.active w.slot inside).1
  rw [atNode.clause.trigger] at varBound
  have hi := atNode.physical.assignments.2
  have ai : (l.assign_at + owner f).toNat = l.assign_at.toNat+SATEnqueue.varIndex f := by
    rw [UInt32.toNat_add,WatchCache.index]; unfold SATEnqueue.varIndex at *; rw [Nat.mod_eq_of_lt (by dsimp [f]; omega)]
  have no := opposite_false atNode.onTrail
  change AssignedFalse l s.mem f at no
  have unavailable : ¬ SignedLookup.read l s.mem f < 2 := by
    rw [atNode.clause.signed _ varBound, SignedLookup.open_iff]
    exact fun h => h.elim no.1 no.2
  have different := replacement_ne l s.mem f w.start j unavailable eligible
  have vd : (Pointer.head (literal l s.mem w.start j)).valid l := ok.newHead
  refine ⟨j,t,tail,first,original,next,different,?_,resume⟩
  apply moveState old vf vd different cut
  · intro g valid
    have moved := lists_after l s.mem f (ns.getLastD SAT_NONE) node w.next w.start w.width j
      layout.regions ok different saved lists (ns++tail) old.physical (old.nodup f vf)
      (fun h valid ne _ inList => separate old vf valid ne inList) cut g valid
    rw [slot] at arena
    change Represents l (relocate l s.mem f _ _ _ _ _ _) g (rekey lists f _ node _ g) at moved
    rw [← arena] at moved
    apply framePtrs moved valid
    intro p vp
    have heads := layout.regions.heads; have links := layout.regions.links
    have blocks := layout.regions.blocks; have scratch := layout.scratch
    have upper : p.addr l < l.watch_block_at.toNat := by
      cases p <;> simp only [Pointer.valid,Pointer.addr] at * <;> omega
    have addr := WatchReplacement.cursor_addr atNode layout.toLayout
    have ne : (l.remap_at+w.clause).toNat ≠ p.addr l := by rw [addr]; omega
    simp only [Pointer.read,after,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne ne]
  · intro q hq
    obtain ⟨active,paired⟩ := old.active _ hq
    unfold Watched; rw [update.headers.count_eq,update.headers.widths _ active]; exact ⟨active,paired⟩
  · intro q hq
    have active := old.active _ hq
    have sib : Watched l s.mem (q ^^^ 1) := by unfold Watched; rw [sibling_owner]; exact active
    have cancel : (q ^^^ 1 = node ^^^ 1) ↔ q = node := by
      constructor
      · intro h; have this := congrArg (fun n : UInt32 => n ^^^ 1) h
        simpa [UInt32.xor_assoc] using this
      · exact fun eq => eq ▸ rfl
    simpa only [watched,cancel] using update.words (q ^^^ 1) sib

end Oak.SATPropagation.WatchForestPropagation
