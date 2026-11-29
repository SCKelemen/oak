import Oak.SATWatchLoadState
import Oak.SATWatchWorld

/-! Combined live database, initialized assignments and bump frontier during
formula loading, before preprocessing or search modifies the row cursors. -/
namespace Oak.SATPropagation.WatchLoad

structure LoaderState (l : SatLayout) (m : Array UInt32) : Prop where
  world : WatchReachability.World l m
  layout : WatchLoad.Layout l m
  packed : PackedTo l m (used l m).toNat
  usedBound : (used l m).toNat ≤ l.store_cap.toNat
  codes : ∀ v : Nat, v < l.vars.toNat → (get l m .assign v).toNat ≤ 2
  reset : ∀ c : UInt32, c.toNat < ActiveDB.count l m → 2 ≤ ActiveDB.width l m c →
    get l m .cursors c.toNat = 2


open Oak SATEnqueue WatchCache WatchInstallLists WatchReachability WatchVisit.Semantics

private theorem copyFuel {l m n u j fuel result}
    (ran : sat_add_learnt.loop1 l m n u j fuel = some result) :
    n.toNat - j.toNat < fuel := by
  induction fuel generalizing m j with
  | zero => simp [sat_add_learnt.loop1] at ran
  | succ f ih =>
    by_cases more : j < n
    · have hj : j.toNat < n.toNat := more
      have incr := Backtrack.addAddr j 1 (by change j.toNat+1 < 2^32; have := n.toNat_lt; omega)
      simp only [sat_add_learnt.loop1,more,decide_true,if_true] at ran
      have tail := ih ran
      rw [incr,UInt32.toNat_one] at tail; omega
    · have : n.toNat ≤ j.toNat := UInt32.not_lt.mp more
      omega

/-- Success at a non-sentinel row forces both source capacity checks and
completion of the literal-copy loop. The allocation bounds rule out a wrapped
store-space test even when the caller supplies no space or fuel hypothesis. -/
theorem LoaderState.admitted {l m n id fuel added out} (s : LoaderState l m)
    (width : n.toNat ≤ l.vars.toNat)
    (run : sat_add_learnt l m n id fuel = some (added,out)) (real : added ≠ SAT_NONE) :
    (row l m).toNat < l.clause_cap.toNat ∧ (used l m).toNat+n.toNat ≤ l.store_cap.toNat ∧
      n.toNat < fuel := by
  let c := row l m
  let u := used l m
  have sa := s.world.layout.regions.store
  have ha := s.world.layout.regions.heads
  have lim := l.watch_next_at.toNat_lt
  have ub : u.toNat ≤ l.store_cap.toNat := s.usedBound
  have uw := Backtrack.addAddr u n (by omega)
  have rc := address s.layout .state (i:=ST_CLAUSES) (by change 0<40; decide)
  have ru := address s.layout .state (i:=ST_STORE_USED) (by change 1<40; decide)
  change (l.state_at+ST_CLAUSES).toNat=addr l .state 0 at rc
  change (l.state_at+ST_STORE_USED).toNat=addr l .state 1 at ru
  simp only [sat_add_learnt,sat_state,sat_set,Option.bind_eq_bind,Option.bind_some,Option.pure_def,rc,ru] at run
  simp only [show m.getD (addr l .state 0) 0 = c from rfl, show m.getD (addr l .state 1) 0 = u from rfl] at run
  split at run
  · rename_i ok
    obtain ⟨cl,sl⟩ : c < l.clause_cap ∧ u+n ≤ l.store_cap := by simpa using ok
    obtain ⟨_,copy,_⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,loop,_⟩ := Option.bind_eq_some_iff.mp copy
    exact ⟨cl,uw ▸ UInt32.le_iff_toNat_le.mp sl,by simpa using copyFuel loop⟩
  · simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq] at run
    exact (real run.1.symm).elim


/-- Neither watch installation writes the shared literal scratch area, even
when stale pointers or other inactive slots contain arbitrary data. -/
private theorem watchScratch {l a out c k fuel} (p : Layout l a) (r : WatchRebuild.Ready l a)
    (live : c.toNat < ActiveDB.count l a) (wide : 2 ≤ ActiveDB.width l a c) (side : k≤1)
    (run : sat_watch l a c k fuel = some ((),out)) (i : Nat) (hi : i < cap l .scratch) :
    get l out .scratch i = get l a .scratch i := by
  let node := 2*c+k
  let lit := WatchRebuild.word l a c k
  let pre := if k=0 then a.setIfInBounds (l.remap_at+c).toNat 2 else a
  let tail := pre.setIfInBounds (l.watch_next_at+node).toNat (pre.getD (l.watch_head_at+lit).toNat 0)
  let linked := tail.setIfInBounds (l.watch_head_at+lit).toNat node
  have rep : out = linked.setIfInBounds (l.watch_block_at+node).toNat
      (linked.getD (l.store_at+linked.getD (l.starts_at+c).toNat 0+(1-k)).toNat 0) := by
    by_cases hz : k=0 <;> simpa [sat_watch,node,lit,WatchRebuild.word,WatchSearch.literal,pre,tail,linked,hz] using run.symm
  obtain ⟨_,own,_,valid,_⟩ := encoded r.layout r.db live side
  have watchedNode : Watched l a node := by change Watched l a (2*c+k); rw [Watched,own]; exact ⟨live,wide⟩
  have hl := r.heads _ watchedNode
  rw [watched_encoded r.layout r.db live wide side] at hl
  have hnode : node.toNat < 2*l.clause_cap.toNat := valid
  have hrow := Nat.lt_of_lt_of_le live r.db.bounded
  have neq (reg : Region) (j : UInt32) (hj : j.toNat < cap l reg) (other : reg ≠ .scratch) :
      (base l reg+j).toNat ≠ addr l .scratch i := by
    rw [address p reg hj]; exact p.apart _ _ _ _ other hj hi
  have nb := neq .blockers node hnode (by decide)
  have nh := neq .heads lit hl (by decide)
  have nl := neq .links node hnode (by decide)
  have nc := neq .cursors c hrow (by decide)
  simp only [base] at nb nh nl nc
  change out.getD (addr l .scratch i) 0 = _
  rw [rep,Backtrack.readAway _ nb,
    show linked.getD (addr l .scratch i) 0 = tail.getD (addr l .scratch i) 0 from Backtrack.readAway _ nh,
    show tail.getD (addr l .scratch i) 0 = pre.getD (addr l .scratch i) 0 from Backtrack.readAway _ nl]
  by_cases hz : k=0
  · simp only [pre,if_pos hz]; exact Backtrack.readAway _ nc
  · simp [pre,hz]

private theorem Appended.wordsBounded {l m a c u n} (h : Appended l m a c u n)
    (packed : PackedTo l m u.toNat) (before : BoundedWords l m)
    (valid : ∀ i, i<n.toNat → varIndex (get l m .scratch i)<l.vars.toNat) : BoundedWords l a := by
  intro d hd i hi
  by_cases new : d=c
  · subst d; rw [h.newWidth] at hi
    rw [word,h.newStart,Nat.add_assoc]
    change varIndex (get l a .store (u.toNat+i)) < _
    rw [h.newWords _ hi]; exact valid _ hi
  · have sm : d.toNat<c.toNat := by
      rw [h.count] at hd
      have ne : d.toNat≠c.toNat := fun eq => new (UInt32.toNat_inj.mp eq)
      omega
    rw [h.widths _ sm] at hi
    have old := h.oldCount ▸ sm
    have endAt := packed _ old
    have eq := h.oldWords (ActiveDB.start l m d+i) (by omega)
    rw [word,h.starts _ sm,Nat.add_assoc]
    change varIndex (get l a .store (ActiveDB.start l m d+i)) < _
    rw [eq]; simpa only [get,addr,base,word,Nat.add_assoc] using before d old i hi

private theorem Appended.priorInstalled {l m a c u n} (h : Appended l m a c u n)
    (s : LoaderState l m) (cursor : u=used l m) : WatchRebuild.Installed l a (WatchRebuild.Earlier l a c) := by
  subst u
  have db := s.world.installed.db
  have old {q} (hq : WatchRebuild.Earlier l a c q) : Watched l m q :=
    ⟨h.oldCount ▸ hq.2,h.widths _ hq.2 ▸ hq.1.2⟩
  obtain ⟨lists,forest⟩ := s.world.installed.forest
  refine ⟨⟨lists,(h.installed s.packed forest).congr (fun q => ⟨fun w => ⟨h.old_active w,h.oldCount ▸ w.1⟩,old⟩) (fun _ _ => rfl)⟩,?_,?_⟩
  · intro q hq
    have prev := old hq
    have vb := boundedNode db prev
    have ha := address s.layout .blockers (i:=q) vb
    have oldCache := s.world.installed.cache q prev
    have width := prev.2
    have off := UInt32.toNat_sub_of_le (1:UInt32) (q&&&1) UInt32.and_le_right
    have span := s.packed _ prev.1
    have atWord : (oppositeSlot q).toNat ≤ 1 := by unfold oppositeSlot; rw [off]; change 1-_≤1; omega
    have eq := h.oldWords (ActiveDB.start l m (owner q)+(oppositeSlot q).toNat) (by omega)
    unfold cached at oldCache ⊢
    change (l.watch_block_at+q).toNat = _ at ha
    rw [ha] at oldCache ⊢
    rw [show a.getD (addr l .blockers q.toNat) 0 = m.getD (addr l .blockers q.toNat) 0 from h.blockers _ vb,oldCache]
    unfold opposite; rw [h.starts _ hq.2]
    simpa only [get,addr,base,Nat.add_assoc] using eq.symm
  · intro q hq _
    have prev := old hq
    exact (h.cursors _ (Nat.lt_of_lt_of_le prev.1 db.bounded)).trans (s.reset _ prev.1 prev.2)

end Oak.SATPropagation.WatchLoad
