import Oak.SATInsertSemantics
import Oak.SATRowOrder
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
  qhead : get l m .state 4 = 0
  ordered : ActiveDB.Ordered l m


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


/-- Neither installation writes the reader’s seen flags or the shared
literal scratch, including when inactive slots contain arbitrary data. -/
private theorem watchReaderFrame {l a out c k fuel} (p : Layout l a) (r : WatchRebuild.Ready l a)
    (live : c.toNat < ActiveDB.count l a) (wide : 2 ≤ ActiveDB.width l a c) (side : k≤1)
    (run : sat_watch l a c k fuel = some ((),out)) (key : Region) (kind : key=.scratch ∨ key=.seen ∨ key=.signed)
    (i : Nat) (hi : i < cap l key) :
    get l out key i = get l a key i := by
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
  have neq (reg : Region) (j : UInt32) (hj : j.toNat < cap l reg) (other : reg ≠ key) :
      (base l reg+j).toNat ≠ addr l key i := by
    rw [address p reg hj]; exact p.apart _ _ _ _ other hj hi
  have nb := neq .blockers node hnode (by rcases kind with rfl | rfl | rfl <;> decide)
  have nh := neq .heads lit hl (by rcases kind with rfl | rfl | rfl <;> decide)
  have nl := neq .links node hnode (by rcases kind with rfl | rfl | rfl <;> decide)
  have nc := neq .cursors c hrow (by rcases kind with rfl | rfl | rfl <;> decide)
  simp only [base] at nb nh nl nc
  change out.getD (addr l key i) 0 = _
  rw [rep,Backtrack.readAway _ nb,
    show linked.getD (addr l key i) 0 = tail.getD (addr l key i) 0 from Backtrack.readAway _ nh,
    show tail.getD (addr l key i) 0 = pre.getD (addr l key i) 0 from Backtrack.readAway _ nl]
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


/-- Interpret the tail of the insertion as the final row of a partial rebuild.
The same two observed calls supply the watch effects and scratch framing. -/
private theorem observedRow {l a out} {c n added : UInt32} {fuel} (p : Layout l a) (r : WatchRebuild.Ready l a)
    (live : c.toNat < l.clause_cap.toNat) (count : ActiveDB.count l a=c.toNat+1) (width : ActiveDB.width l a c=n.toNat)
    (run : (do
      if 2≤n then
        let (_,mid) ← sat_watch l a c 0 fuel
        let (_,endMem) ← sat_watch l mid c 1 fuel
        pure (c,endMem)
      else pure (c,a)) = some (added,out)) :
    added=c ∧ WatchRebuild.Rows l (c+1) c a out ∧
      ∀ key : Region, key=.scratch ∨ key=.seen ∨ key=.signed → ∀ i, i<cap l key → get l out key i=get l a key i := by
  have cap := l.clause_cap.toNat_lt
  have inc : (c+1).toNat=c.toNat+1 := Backtrack.addAddr c 1 (by change c.toNat+1<2^32; omega)
  have next : c<c+1 := UInt32.lt_iff_toNat_lt.mpr (by omega)
  have inDb : c.toNat < ActiveDB.count l a := by omega
  have rowAddr := address p .lengths (i:=c) live
  have len : WatchRebuild.lengthWord l a c = n := by
    apply UInt32.toNat_inj.mp
    simpa only [WatchRebuild.lengthWord,show (l.lengths_at+c).toNat = _ from rowAddr,ActiveDB.width,addr,base] using width
  by_cases wide : 2≤n
  · have call (m : Array UInt32) (slot : UInt32) : ∃ b, sat_watch l m c slot fuel = some ((),b) := by
      unfold sat_watch; split <;> exact ⟨_,rfl⟩
    obtain ⟨mid,fst⟩ := call a 0
    obtain ⟨endMem,snd⟩ := call mid 1
    simp only [wide,if_true,fst,snd,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    have hw : 2 ≤ ActiveDB.width l a c := width ▸ UInt32.le_iff_toNat_le.mp wide
    have fm := (WatchRebuild.installWrites r inDb hw (by decide) fst).1
    have hd := fm.headers r.layout r.db
    refine ⟨rfl,.pair next (len ▸ wide) fst snd (.done _),?_⟩
    intro key kind i hi
    exact (watchReaderFrame (p.of_size fm.size) (fm.ready r) (hd.count_eq ▸ inDb) (hd.widths _ inDb ▸ hw)
      (by decide) snd key kind i hi).trans (watchReaderFrame p r inDb hw (by decide) fst key kind i hi)
  · simp only [wide,if_false,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨rfl,.skip next (len ▸ UInt32.not_le.mp wide) (.done _),fun _ _ _ _ => rfl⟩

private theorem trailFrame {l m out} (s : LoaderState l m) (grow : ActiveDB.count l m ≤ ActiveDB.count l out)
    (len : trailCount l out=trailCount l m)
    (stable : ∀ (r : Region), r=.trail ∨ r=.reason ∨ r=.assign →
      ∀ i, i < l.vars.toNat → get l out r i=get l m r i) : PropagationTrail.Coherent l out := by
  let tr := s.world.trail
  have same : trail l out=trail l m := by
    unfold trail; rw [len]
    exact List.map_congr_left (fun i hi => stable .trail (Or.inl rfl) i
      (Nat.lt_of_lt_of_le (List.mem_range.mp hi) tr.fits))
  refine ⟨by simpa only [PropagationTrail.variables,same] using tr.distinct,by simpa only [same] using tr.bounded,?_,?_⟩
  · rw [same]; intro w hw
    exact (stable .assign (.inr (.inr rfl)) _ (tr.bounded w hw)).trans (tr.assigned w hw)
  · rw [same]; intro w hw
    have eq : PropagationTrail.reason l out w = PropagationTrail.reason l m w := stable .reason (.inr (.inl rfl)) _ (tr.bounded w hw)
    rw [eq]; exact fun ne => Nat.lt_of_lt_of_le (tr.live w hw ne) grow

/-- Successful production insertion extends the complete loaded arena. Row
space, literal space, and copy fuel follow from the observed non-sentinel
return. The normalized input supplies only its width and valid variables. -/
private theorem LoaderState.insert_result {l m n id fuel added out} (s : LoaderState l m)
    (validSize : n.toNat≤l.vars.toNat)
    (validWords : ∀ i, i<n.toNat → varIndex (get l m .scratch i)<l.vars.toNat)
    (run : sat_add_learnt l m n id fuel = some (added,out)) (real : added≠SAT_NONE) :
    LoaderState l out ∧ added.toNat < ActiveDB.count l out ∧
      Inserted l m out n added := by
  let c := row l m
  let u := used l m
  let a := publish l m c u n id
  have ⟨room,space,fuelFit⟩ := s.admitted validSize run real
  change c.toNat<l.clause_cap.toNat at room
  change u.toNat+n.toNat≤l.store_cap.toNat at space
  have scratch : n.toNat ≤ cap l .scratch := by change _≤l.vars.toNat+1; omega
  have h := appended s.layout n id room space scratch
  change Appended l m a c u n at h
  have size : a.size=m.size := publish_size _ _ _ _ _ _
  have lay := s.world.layout.of_size size
  have p := s.layout.of_size size
  obtain ⟨db,packed⟩ := h.represented s.world.installed.db s.packed room space
  have bounded := h.wordsBounded s.packed s.world.installed.bounded validWords
  have rd (r : Region) (i : Nat) (hi : i<cap l r) :
      get l a r i = wordAt l m c u n id r i := publish_read s.layout c u n id r i room space scratch hi
  have prior (r : Region) (which : r=.assign ∨ r=.reason ∨ r=.trail ∨ r=.scratch)
      (i : Nat) (hi : i<cap l r) : get l a r i = get l m r i := by
    rw [rd _ _ hi]
    rcases which with rfl|rfl|rfl|rfl <;> simp [wordAt,headerWord]
  have codes (v : Nat) (hv : v<l.vars.toNat) : (get l a .assign v).toNat≤2 := by
    rw [prior .assign (.inl rfl) v hv]; exact s.codes _ hv
  have rows : WatchReachability.Rows l a := ⟨db,bounded,fun d hd i hi => codes _ (bounded d hd i hi)⟩
  have ready := rows.rebuildReady lay
  rw [WatchLoad.insert s.layout n id fuel room space scratch fuelFit] at run
  have observed := observedRow p ready room h.count h.newWidth run
  obtain ⟨addedEq,trace,stays⟩ := observed
  have succEq : (c+1).toNat=ActiveDB.count l a := by
    rw [h.count,Backtrack.addAddr _ _ (by have := l.clause_cap.toNat_lt; change c.toNat+1<2^32; omega),UInt32.toNat_one]
  obtain ⟨fr,complete⟩ := trace.complete ready succEq (h.priorInstalled s rfl)
  have hdr := fr.headers lay db
  have inOut := rows.rebuildFrame lay fr
  have allSize := fr.size.trans size
  have layoutOut := s.layout.of_size allSize
  have off := lay.regions.store
  have before := lay.trailStarts
  have starts := lay.starts
  have lenStore := lay.lengths
  have al := lay.assignments
  have rt := s.world.storage.reasonTrail
  have stable (r : Region) (which : r=.trail ∨ r=.reason ∨ r=.assign) (i : Nat) (hi : i<l.vars.toNat) :
      get l out r i = get l m r i := by
    rcases which with rfl|rfl|rfl
    · exact (fr.read _ (.inl (by change l.trail_at.toNat+i < _; omega))).trans (prior .trail (by simp) i hi)
    · exact (fr.read _ (.inl (by change l.reason_at.toNat+i < _; omega))).trans (prior .reason (by simp) i hi)
    · exact (fr.read _ (.inl (by change l.assign_at.toNat+i < _; omega))).trans (prior .assign (by simp) i hi)
  have signed := signed_frame s.layout s.world.signed (stable .assign (by simp)) (fun i hi => by
    have after := stays .signed (Or.inr (Or.inr rfl)) i hi
    have before := rd .signed i hi
    exact after.trans (by simpa [wordAt,headerWord] using before))
  have count := hdr.count_eq.trans h.count
  have trLen : trailCount l out=trailCount l m := by
    change get l out .state 3 = _
    rw [show get l out .state 3=get l a .state 3 from fr.read _ (.inr (by change _≤l.state_at.toNat+3; omega)),rd .state 3 (by simp [cap])]
    simp [wordAt,headerWord,trailCount,countSlot,ST_TRAIL_LEN,get,addr,base]
  have coherent := trailFrame s (by rw [h.oldCount,count]; omega) trLen stable
  have endUsed : used l out = u+n := by
    change get l out .state 1 = _
    rw [show get l out .state 1=get l a .state 1 from fr.read _ (.inr (by change _≤l.state_at.toNat+1; omega)),rd .state 1 (by simp [cap])]
    simp [wordAt]
  have usedNat : (used l out).toNat=u.toNat+n.toNat := by
    rw [endUsed,Backtrack.addAddr _ _ (by have := l.store_cap.toNat_lt; omega)]
  refine ⟨⟨⟨lay.of_size fr.size,allSize.symm ▸ s.world.storage,coherent,⟨inOut,complete.lists,complete.cache,?_⟩,signed⟩,
    layoutOut,?_,usedNat ▸ space,?_,complete.cursors,?_,(h.ordered s.ordered s.packed).headers hdr⟩,?_,?_⟩
  · intro d hd long
    change 2 ≤ WatchRebuild.cursorAt l out d ∧ (WatchRebuild.cursorAt l out d).toNat < _
    rw [complete.cursors d hd (by omega)]
    exact ⟨by decide,long⟩
  · intro d hd
    rw [hdr.count_eq] at hd
    rw [usedNat,hdr.starts _ hd,hdr.widths _ hd]; exact packed _ hd
  · intro v hv; rw [stable .assign (by simp) v hv]; exact s.codes _ hv
  · rw [show get l out .state 4=get l a .state 4 from fr.read _ (.inr (by change _≤l.state_at.toNat+4; omega)),rd .state 4 (by simp [cap])]
    simpa [wordAt,headerWord] using s.qhead
  · rw [addedEq,count]; omega
  · rw [addedEq]
    apply h.inserted lay db s.packed fr
    · exact stable .assign (by simp)
    · intro v hv
      have same := rd .seen v hv
      simpa [wordAt,headerWord] using (stays .seen (Or.inr (Or.inl rfl)) v hv).trans same
    · intro i hi
      exact (stays .scratch (Or.inl rfl) i (by omega)).trans (prior .scratch (by simp) i (by omega))

/-- A successful non-sentinel source insertion establishes the complete
loader state, a live output row and preservation of its input scratch. -/
theorem LoaderState.insert {l m n id fuel added out} (s : LoaderState l m)
    (validSize : n.toNat≤l.vars.toNat)
    (validWords : ∀ i, i<n.toNat → varIndex (get l m .scratch i)<l.vars.toNat)
    (run : sat_add_learnt l m n id fuel = some (added,out)) (real : added≠SAT_NONE) :
    LoaderState l out ∧ added.toNat < ActiveDB.count l out ∧
      (∀ i, i<n.toNat → get l out .scratch i=get l m .scratch i) := by
  obtain ⟨state,live,written⟩ := s.insert_result validSize validWords run real
  exact ⟨state,live,written.scratch⟩

/-- Connect the exact active-clause, assignment and reader-flag semantics
to a returning call of the checked insertion function. -/
theorem LoaderState.insert_semantics {l m n id fuel added out} (s : LoaderState l m)
    (validSize : n.toNat≤l.vars.toNat)
    (validWords : ∀ i, i<n.toNat → varIndex (get l m .scratch i)<l.vars.toNat)
    (run : sat_add_learnt l m n id fuel = some (added,out)) (real : added≠SAT_NONE) :
    Inserted l m out n added :=
  (s.insert_result validSize validWords run real).2.2

end Oak.SATPropagation.WatchLoad
