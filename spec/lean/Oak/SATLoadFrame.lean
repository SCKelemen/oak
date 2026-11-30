import Oak.SATLoadState

/-! Preserve the clause database, watch lists and trail while reading the next
row, writing loader flags, or enqueuing a newly loaded unit clause. -/
namespace Oak.SATPropagation.WatchLoad
open Oak SATEnqueue PropagationTrail WatchReachability WatchCache WatchSearch.Relocation WatchVisit.Semantics

/-- These are the physical cells used by the loading invariant. The reader
temporarily marks variables and writes scratch. Loading also updates flags. -/
def preserved (r : Region) (i : Nat) : Prop :=
  r ≠ .scratch ∧ r ≠ .seen ∧ (r = .state → i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4)

theorem LoaderState.framed_headers {l m out} (s : LoaderState l m)
    (same : ∀ r i, preserved r i → i < cap l r → get l out r i=get l m r i) :
    ActiveDB.Headers l m out := by
  have countCell := same .state 0 (by simp [preserved]) (by simp [cap])
  have cc : ActiveDB.count l out=ActiveDB.count l m := by
    simpa only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,get,addr,base,Nat.add_zero]
      using congrArg UInt32.toNat countCell
  exact ⟨cc,fun c hc => congrArg UInt32.toNat
    (same .starts _ (by simp [preserved]) (Nat.lt_of_lt_of_le hc s.world.installed.db.bounded)),
    fun c hc => congrArg UInt32.toNat (same .lengths _ (by simp [preserved]) (Nat.lt_of_lt_of_le hc s.world.installed.db.bounded))⟩

theorem LoaderState.frame {l m out} (s : LoaderState l m) (size : out.size=m.size)
    (same : ∀ r i, preserved r i → i < cap l r → get l out r i=get l m r i) : LoaderState l out := by
  let old := s.world.installed
  have usedCell := same .state 1 (by simp [preserved]) (by simp [cap])
  have tc : trailCount l out=trailCount l m := same .state 3 (by simp [preserved]) (by simp [cap])
  have hdr := s.framed_headers same
  have cc := hdr.count_eq
  have words (c : UInt32) (hc : c.toNat<ActiveDB.count l m) (i : Nat) (hi : i<ActiveDB.width l m c) :
      word l out c i=word l m c i := by
    unfold word
    rw [hdr.starts _ hc]
    have span := old.db.store _ hc
    simpa only [get,addr,base,Nat.add_assoc] using
      same .store (ActiveDB.start l m c+i) (by simp [preserved]) (by change _<l.store_cap.toNat; omega)
  have watched (n : UInt32) : Watched l m n ↔ Watched l out n := by
    unfold Watched
    rw [cc]
    exact and_congr_right (fun hn => by rw [hdr.widths _ hn])
  have oppositeEq (n : UInt32) (hn : Watched l m n) : opposite l out n=opposite l m n := by
    have wide := hn.2
    have b := WatchCache.otherIndex n
    exact words _ hn.1 _ (by omega)
  have trailEq : trail l out=trail l m := by
    unfold trail
    rw [tc]
    exact List.map_congr_left (fun i hi => same .trail i (by simp [preserved])
      (Nat.lt_of_lt_of_le (List.mem_range.mp hi) s.world.trail.fits))
  have tr := s.world.trail
  have coherent : Coherent l out := by
    refine ⟨by simpa only [variables,trailEq] using tr.distinct,by simpa only [trailEq] using tr.bounded,?_,?_⟩
    · rw [trailEq]
      intro w hw
      exact (same .assign _ (by simp [preserved]) (tr.bounded _ hw)).trans (tr.assigned _ hw)
    · rw [trailEq,cc]
      intro w hw
      have hr : reason l out w=reason l m w := same .reason _ (by simp [preserved]) (tr.bounded _ hw)
      rw [hr]
      exact tr.live _ hw
  have bound : BoundedWords l out := by
    intro c hc i hi
    rw [cc] at hc
    rw [hdr.widths _ hc] at hi
    rw [words _ hc i hi]
    exact old.bounded _ hc i hi
  have codes (v : Nat) (hv : v<l.vars.toNat) : (get l out .assign v).toNat ≤ 2 := by
    rw [same .assign _ (by simp [preserved]) hv]; exact s.codes _ hv
  have reset (c : UInt32) (hc : c.toNat<ActiveDB.count l out) (hw : 2 ≤ ActiveDB.width l out c) :
      get l out .cursors c.toNat=2 := by
    rw [cc] at hc
    rw [hdr.widths _ hc] at hw
    rw [same .cursors _ (by simp [preserved]) (Nat.lt_of_lt_of_le hc old.db.bounded)]
    exact s.reset c hc hw
  have forest : ∃ lists, WatchInstallLists.State l out (Watched l out) lists := by
    obtain ⟨lists,h⟩ := old.forest
    refine ⟨lists,(h.frame (fun n hn => (watched n).1 hn) ?_ ?_).congr watched (fun _ _ => rfl)⟩
    · intro n hn
      rw [WatchInstallLists.watched_at,WatchInstallLists.watched_at l m]
      have wide := hn.2
      have side := WatchCache.parity n
      exact words _ hn.1 _ (by omega)
    · intro ptr hp; cases ptr with
      | head f => exact same .heads _ (by simp [preserved]) hp
      | link n => exact same .links _ (by simp [preserved]) hp
  have cache : Exact l out := by
    intro n hn
    have live := (watched n).2 hn
    have hv := boundedNode old.db live
    have ad := address s.layout .blockers (i:=n) hv
    unfold cached
    change (l.watch_block_at+n).toNat = _ at ad
    rw [ad,oppositeEq n live]
    exact (same .blockers _ (by simp [preserved]) hv).trans (by simpa only [cached,ad] using old.cache n live)
  have signed := signed_frame s.layout s.world.signed (fun i => same .assign i (by simp [preserved]))
    (fun i => same .signed i (by simp [preserved]))
  refine ⟨⟨s.world.layout.of_size size,size.symm ▸ s.world.storage,coherent,
    ⟨⟨hdr.transport old.db,bound,fun c hc i hi => codes _ (bound c hc i hi)⟩,forest,cache,?_⟩,signed⟩,
    s.layout.of_size size,?_,?_,codes,reset,
    (same .state 4 (by simp [preserved]) (by simp [cap])).trans s.qhead,s.ordered.headers hdr⟩
  · intro c hc wide
    change 2 ≤ get l out .cursors c.toNat ∧ (get l out .cursors c.toNat).toNat < ActiveDB.width l out c
    rw [reset c hc (by omega)]; exact ⟨by decide,wide⟩
  · intro c hc
    rw [cc] at hc
    rw [hdr.starts _ hc,hdr.widths _ hc,show used l out=used l m from usedCell]
    exact s.packed c hc
  · rw [show used l out=used l m from usedCell]; exact s.usedBound

theorem LoaderState.reader {l m out words at_ n k} (s : LoaderState l m)
    (rd : ReadFrame l m out words at_ n k) : LoaderState l out :=
  s.frame rd.size (fun r i h hi => rd.other r i h.1 h.2.1 hi)

theorem LoaderState.flag {l m} (s : LoaderState l m) (k x : UInt32) (hi : k.toNat<40)
    (flag : k.toNat≠0 ∧ k.toNat≠1 ∧ k.toNat≠3 ∧ k.toNat≠4) :
    LoaderState l (m.setIfInBounds (l.state_at+k).toNat x) := by
  have ad := address s.layout .state (i:=k) hi
  change (l.state_at+k).toNat=_ at ad
  rw [ad]
  apply s.frame (by simp)
  intro r i keep bound
  change get l (put l m .state k.toNat x) r i = _
  rw [write_read s.layout rfl .state r hi bound]
  apply if_neg
  rintro ⟨rfl,rfl⟩
  rcases keep.2.2 rfl with eq | eq | eq | eq <;> simp_all

/-- A unit loaded from input has an allocated trail slot as soon as its variable
is free. Keep the physical database frontier and every initialized cursor. -/
theorem LoaderState.enqueue {l m out w c fuel} (s : LoaderState l m)
    (valid : varIndex w < l.vars.toNat) (free : value l m (varIndex w)=0)
    (live : c.toNat<ActiveDB.count l m) (run : sat_enqueue l m w c fuel = some ((),out)) :
    LoaderState l out := by
  have room := s.world.trail.ready s.world.storage valid free
  have e := of_run room run
  have hdr := (ActiveDB.enqueue_frame s.world.layout s.world.installed.db room run).1
  have same (r : Region) (i : Nat) (hi : i < cap l r)
      (safe : r≠.assign ∧ r≠.level ∧ r≠.reason ∧ r≠.trail ∧ (r=.state → i≠3) ∧ r≠.signed) :
      get l out r i = get l m r i := by
    have neq (t : Region) (j : Nat) (ne : r≠t) (hj : j<cap l t) :=
      s.layout.apart r t i j ne hi hj
    have counter : addr l r i≠countSlot l := by
      by_cases eq : r=.state
      · subst r; change l.state_at.toNat+i≠l.state_at.toNat+3; have := safe.2.2.2.2.1 rfl; omega
      · exact neq .state 3 eq (by simp [cap])
    have poles := signed_poles valid
    have unchanged := e.frame _ (neq .assign _ safe.1 valid) (neq .level _ safe.2.1 valid)
      (neq .reason _ safe.2.2.1 valid) (neq .trail _ safe.2.2.2.1 room.trailRoom) counter
      (neq .signed _ safe.2.2.2.2.2 poles.1)
      (neq .signed _ safe.2.2.2.2.2 poles.2)
    simp only [get,Array.getD_eq_getD_getElem?,unchanged]
  have u : used l out = used l m := same .state 1 (by simp [cap]) (by simp)
  refine ⟨s.world.enqueue room free (fun _ => live) run,s.layout.of_size e.size,?_,u ▸ s.usedBound,?_,?_,
    (same .state 4 (by simp [cap]) (by simp)).trans s.qhead,s.ordered.headers hdr⟩
  · intro d hd
    rw [hdr.count_eq] at hd
    rw [hdr.starts _ hd,hdr.widths _ hd,u]; exact s.packed _ hd
  · intro v hv
    by_cases eq : v=varIndex w
    · subst v; change (out.getD (assignSlot l w) 0).toNat ≤ 2
      rw [e.assignment]; unfold assignedValue; split <;> decide
    · change (value l out v).toNat ≤ 2
      rw [assignment_unchanged room e v hv eq]; exact s.codes _ hv
  · intro d hd wide
    rw [hdr.count_eq] at hd
    rw [hdr.widths _ hd] at wide
    rw [same .cursors _ (Nat.lt_of_lt_of_le hd s.world.installed.db.bounded) (by simp)]
    exact s.reset _ hd wide

end Oak.SATPropagation.WatchLoad
