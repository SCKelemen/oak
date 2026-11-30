import Oak.SATWatchRead
import Oak.SATWatchInstallLists

/-! Transport active clause bounds and the already installed lists to the
published row, then compose both real Oak watch installations. -/
namespace Oak.SATPropagation.WatchLoad
open Oak WatchCache WatchInstallLists WatchSearch.Relocation

/-- Old literal spans end at or before the current bump cursor. A compacted
or newly initialized arena has this property; an arbitrary disjoint database
need not. -/
def PackedTo (l : SatLayout) (m : Array UInt32) (u : Nat) :=
  ∀ d : UInt32, d.toNat<ActiveDB.count l m → ActiveDB.start l m d+ActiveDB.width l m d≤u

structure Appended (l : SatLayout) (m a : Array UInt32) (c u n : UInt32) : Prop where
  oldCount : ActiveDB.count l m=c.toNat
  count : ActiveDB.count l a=c.toNat+1
  newStart : ActiveDB.start l a c=u.toNat
  newWidth : ActiveDB.width l a c=n.toNat
  starts : ∀ d : UInt32, d.toNat<c.toNat → ActiveDB.start l a d=ActiveDB.start l m d
  widths : ∀ d : UInt32, d.toNat<c.toNat → ActiveDB.width l a d=ActiveDB.width l m d
  oldWords : ∀ i, i<u.toNat → get l a .store i=get l m .store i
  newWords : ∀ i, i<n.toNat → get l a .store (u.toNat+i)=get l m .scratch i
  ptr : ∀ ptr : Pointer, ptr.valid l → ptr.read l a=ptr.read l m
  blockers : ∀ i, i<cap l .blockers → get l a .blockers i=get l m .blockers i
  cursors : ∀ i, i<cap l .cursors → get l a .cursors i=get l m .cursors i

private theorem count_row (l : SatLayout) (m : Array UInt32) : ActiveDB.count l m=(row l m).toNat := by
  simp [ActiveDB.count,Queue.word,ST_CLAUSES,row,get,addr,base]

theorem appended {l m} (p : Layout l m) (n id : UInt32)
    (live : (row l m).toNat<l.clause_cap.toNat) (space : (used l m).toNat+n.toNat≤l.store_cap.toNat)
    (scratch : n.toNat≤cap l .scratch) :
    Appended l m (publish l m (row l m) (used l m) n id) (row l m) (used l m) n := by
  let c := row l m
  let u := used l m
  let a := publish l m c u n id
  change Appended l m a c u n
  have rd := publish_read p c u n id
  change u.toNat+n.toNat≤l.store_cap.toNat at space
  change c.toNat<l.clause_cap.toNat at live
  have old (r : Region) (i : Nat) (hi : i<cap l r) := rd r i live space scratch hi
  refine ⟨count_row _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [count_row]; change (get l a .state 0).toNat = c.toNat+1
    rw [old .state 0 (by simp [cap])]
    simp only [wordAt,true_and,if_true,UInt32.toNat_add,show (1:UInt32).toNat=1 by rfl]
    rw [Nat.mod_eq_of_lt (by have := l.clause_cap.toNat_lt; omega)]
  · change (get l a .starts c.toNat).toNat=u.toNat
    rw [old .starts _ live]; simp [wordAt,headerWord]
  · change (get l a .lengths c.toNat).toNat=n.toNat
    rw [old .lengths _ live]; simp [wordAt,headerWord]
  · intro d hd
    change (get l a .starts d.toNat).toNat=(get l m .starts d.toNat).toNat
    rw [old .starts _ (by change _<l.clause_cap.toNat; omega)]
    simp [wordAt,headerWord,Nat.ne_of_lt hd]
  · intro d hd
    change (get l a .lengths d.toNat).toNat=(get l m .lengths d.toNat).toNat
    rw [old .lengths _ (by change _<l.clause_cap.toNat; omega)]
    simp [wordAt,headerWord,Nat.ne_of_lt hd]
  · intro i hi
    rw [old .store _ (by change _<l.store_cap.toNat; omega)]
    simp [wordAt,headerWord,Nat.not_le.mpr hi]
  · intro i hi
    rw [old .store _ (by change _<l.store_cap.toNat; omega)]
    simp [wordAt,hi]
  · intro ptr valid
    cases ptr with
    | head f =>
      change get l a .heads f.toNat=get l m .heads f.toNat
      rw [old .heads _ valid]; simp [wordAt,headerWord]
    | link node =>
      change get l a .links node.toNat=get l m .links node.toNat
      rw [old .links _ valid]; simp [wordAt,headerWord]
  · intro i hi; rw [old .blockers _ hi]; simp [wordAt,headerWord]
  · intro i hi; rw [old .cursors _ hi]; simp [wordAt,headerWord]

theorem Appended.represented {l m a c u n} (h : Appended l m a c u n) (db : ActiveDB.RepresentedDB l m)
    (packed : PackedTo l m u.toNat) (live : c.toNat<l.clause_cap.toNat) (space : u.toNat+n.toNat≤l.store_cap.toNat) :
    ActiveDB.RepresentedDB l a ∧ PackedTo l a (u.toNat+n.toNat) := by
  have old {d : UInt32} (small : d.toNat<c.toNat) := packed d (h.oldCount ▸ small)
  have classify {d : UInt32} (hd : d.toNat<ActiveDB.count l a) : d=c ∨ d.toNat<c.toNat := by
    rw [h.count] at hd
    by_cases eq : d.toNat=c.toNat
    · exact Or.inl (UInt32.toNat_inj.mp eq)
    · exact Or.inr (by omega)
  have bounded : PackedTo l a (u.toNat+n.toNat) := by
    intro d hd
    rcases classify hd with rfl | small
    · rw [h.newStart,h.newWidth]; exact Nat.le_refl _
    · rw [h.starts _ small,h.widths _ small]; have := old small; omega
  refine ⟨⟨h.count ▸ (by omega),fun d hd => Nat.le_trans (bounded d hd) space,?_⟩,bounded⟩
  intro d e hd he ne
  rcases classify hd with rfl | sd <;> rcases classify he with rfl | se
  · exact (ne rfl).elim
  · exact Or.inr (by rw [h.starts _ se,h.widths _ se,h.newStart]; exact old se)
  · exact Or.inl (by rw [h.starts _ sd,h.widths _ sd,h.newStart]; exact old sd)
  · rw [h.starts _ sd,h.widths _ sd,h.starts _ se,h.widths _ se]
    exact db.disjoint _ _ (h.oldCount ▸ sd) (h.oldCount ▸ se) ne

theorem Appended.old_active {l m a c u n q} (h : Appended l m a c u n) (hw : Watched l m q) :
    Watched l a q := by
  have small := h.oldCount ▸ hw.1
  exact ⟨h.count ▸ (by omega),h.widths _ small ▸ hw.2⟩

theorem Appended.old_watched {l m a c u n q} (h : Appended l m a c u n) (packed : PackedTo l m u.toNat)
    (hw : Watched l m q) : watched l a q=watched l m q := by
  have small := h.oldCount ▸ hw.1
  rw [watched_at,watched_at l m,h.starts _ small]
  have width := hw.2
  have span := packed _ hw.1
  have side := parity q
  simpa only [get,addr,base,Nat.add_assoc] using
    h.oldWords (ActiveDB.start l m (owner q)+(q&&&1).toNat) (by omega)

theorem Appended.installed {l m a c u n installed lists} (h : Appended l m a c u n)
    (packed : PackedTo l m u.toNat) (prior : State l m installed lists) : State l a installed lists :=
  prior.frame (fun q hq => h.old_active (prior.active q hq))
    (fun q hq => h.old_watched packed (prior.active q hq)) h.ptr

end Oak.SATPropagation.WatchLoad
