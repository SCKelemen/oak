import Oak.SATPropagationExtracted

/-! Exact space reserved for the positive parents of one elimination pivot.
The scanner and the writer below are generated from the checked Oak program. -/
namespace Oak.SATPropagation.EliminationSpace

abbrev used (l : SatLayout) (a : Array UInt32) :=
  a.getD (l.state_at + ST_ELIM_USED).toNat 0
abbrev parentAt (l : SatLayout) (a : Array UInt32) (k : UInt32) :=
  a.getD (l.occ_list_at + k).toNat 0
abbrev lengthAt (l : SatLayout) (a : Array UInt32) (c : UInt32) :=
  a.getD (l.lengths_at + c).toNat 0
abbrev lockAt (l : SatLayout) (a : Array UInt32) (c : UInt32) :=
  a.getD (l.lock_at + c).toNat 0

/-- Independent list of the saved lengths in the occurrence interval. -/
def lengths (l : SatLayout) (a : Array UInt32) (k : UInt32) : Nat → List UInt32
  | 0 => []
  | n+1 =>
    let c := parentAt l a k
    let rest := lengths l a (k+1) n
    if lockAt l a c = 2 then rest else lengthAt l a c :: rest

def words : List UInt32 → Nat
  | [] => 0
  | n :: ns => n.toNat + 2 + words ns

private theorem add_one {j : UInt32} (small : j.toNat + 1 < 2^32) :
    (j+1).toNat = j.toNat+1 := by
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt small]

private theorem entry_end {cursor : UInt64} {n : UInt32}
    (small : cursor.toNat+n.toNat+2 < 2^64) :
    (cursor+n.toUInt64+2).toNat = cursor.toNat+n.toNat+2 := by
  simp only [UInt64.toNat_add, UInt32.toNat_toUInt64]
  rw [Nat.mod_eq_of_lt (by omega : cursor.toNat+n.toNat < 2^64)]
  exact Nat.mod_eq_of_lt small

set_option maxRecDepth 4096 in
private theorem scan_loop {l a limit live cursor k fuel} (n : Nat)
    (dist : k.toNat+n=limit.toNat) (enough : n<fuel)
    (small : cursor.toNat+n*(2^32+1)<2^64) (count : live.toNat+n<2^32) :
    ∃ h e, sat_positive_parents.loop1 l a limit live cursor k fuel = some (h,e,limit) ∧
      h.toNat = live.toNat + (lengths l a k n).length ∧
      e.toNat = cursor.toNat + words (lengths l a k n) := by
  induction n generalizing k live cursor fuel with
  | zero =>
    have eq : k=limit := UInt32.toNat_inj.mp (by omega)
    subst k
    cases fuel with
    | zero => omega
    | succ f => exact ⟨live,cursor,by simp [sat_positive_parents.loop1],by simp [lengths],by simp [lengths,words]⟩
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have more : k<limit := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have advance := add_one (j:=k) (by have := limit.toNat_lt; omega)
      have next : (k+1).toNat+n=limit.toNat := by omega
      have rest : n<f := by omega
      rw [Nat.succ_mul] at small
      let c := parentAt l a k
      let w := lengthAt l a c
      have smaller : cursor.toNat+n*(2^32+1)<2^64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) (by simpa only [Nat.add_assoc] using small)
      by_cases deleted : lockAt l a c=2
      · have rows : lengths l a k (n+1) = lengths l a (k+1) n := by
          change (if lockAt l a c=2 then _ else _) = _
          rw [if_pos deleted]
        obtain ⟨h,e,run,ch,ce⟩ := ih (live:=live) (cursor:=cursor) next rest smaller (by omega)
        refine ⟨h,e,?_,rows ▸ ch,rows ▸ ce⟩
        rw [sat_positive_parents.loop1]
        simp only [decide_eq_true_eq,more,if_true, bne_iff_ne]
        change ((if ¬lockAt l a c=2 then _ else _) >>= _) = _
        simpa only [deleted,not_true_eq_false,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some] using run
      · have lim := w.toNat_lt
        have endNat := entry_end (cursor:=cursor) (n:=w) (by omega)
        have liveNat := add_one (j:=live) (by omega)
        have rows : lengths l a k (n+1) = w :: lengths l a (k+1) n := by
          change (if lockAt l a c=2 then _ else _) = _
          rw [if_neg deleted]
        obtain ⟨h,e,run,ch,ce⟩ := ih (live:=live+1) (cursor:=cursor+w.toUInt64+2) next rest
          (by rw [endNat]; omega) (by omega)
        refine ⟨h,e,?_,?_,?_⟩
        · rw [sat_positive_parents.loop1]
          simp only [decide_eq_true_eq,more,if_true,bne_iff_ne]
          change ((if ¬lockAt l a c=2 then _ else _) >>= _) = _
          simpa only [deleted,not_false_eq_true,if_true,sat_elim_parent_end,Option.pure_def,Option.bind_eq_bind,Option.bind_some] using run
        · rw [rows,List.length_cons]; rw [liveNat] at ch; omega
        · rw [rows,words]; rw [endNat] at ce; omega

/-- Admission of an ordered occurrence interval is exactly the bound used
by the preflight proof and is independent of the available extraction fuel. -/
theorem sparse_iff (first limit : UInt32) (fuel : Nat) (ordered : first≤limit) :
    sat_elim_sparse first limit fuel=some true ↔
    limit.toNat-first.toNat ≤ BVE_OCCURRENCE_CAP.toNat := by
  simp only [sat_elim_sparse,Option.pure_def,Option.some.injEq,decide_eq_true_eq,
    UInt32.le_iff_toNat_le,UInt32.toNat_sub_of_le _ _ ordered]

/-- The production scan leaves the arena unchanged and counts precisely the live
parents and their two-word trailers. A SAT candidate has at most ten occurrences
of either sign. -/
theorem reservation (l : SatLayout) (a : Array UInt32) (first limit : UInt32) (fuel : Nat)
    (ordered : first ≤ limit) (bounded : limit.toNat-first.toNat ≤ BVE_OCCURRENCE_CAP.toNat)
    (enough : limit.toNat-first.toNat<fuel) :
    ∃ plan, sat_positive_parents l a first limit fuel = some (plan,a) ∧
      plan.live.toNat = (lengths l a first (limit.toNat-first.toNat)).length ∧
      plan.end_.toNat = (used l a).toNat + words (lengths l a first (limit.toNat-first.toNat)) := by
  change limit.toNat-first.toNat ≤ 10 at bounded
  have order := UInt32.le_iff_toNat_le.mp ordered
  obtain ⟨h,e,run,hl,he⟩ := scan_loop (l:=l) (a:=a) (live:=0) (cursor:=(used l a).toUInt64)
    (k:=first) (limit:=limit) (limit.toNat-first.toNat) (by omega) enough
    (by rw [UInt32.toNat_toUInt64]; have := (used l a).toNat_lt; omega) (by simp; omega)
  refine ⟨⟨h,e⟩,?_,by simpa only [UInt32.toNat_zero,Nat.zero_add] using hl,by simpa only [UInt32.toNat_toUInt64] using he⟩
  simp only [sat_positive_parents,sat_state,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  change ((sat_positive_parents.loop1 l a limit 0 (used l a).toUInt64 first fuel).bind _) = _
  rw [run]
  rfl

theorem words_append (xs ys : List UInt32) : words (xs++ys) = words xs + words ys := by
  induction xs with
  | nil => simp [words]
  | cons n ns ih => simp only [List.cons_append,words,ih]; omega

/-- If the whole reservation is admitted, then every prefix including
the next parent fits. This applies after each previous cursor publication. -/
theorem prefix_fits {cursor capacity : Nat} {before after : List UInt32} {n : UInt32}
    (fits : cursor + words (before ++ n :: after) ≤ capacity) :
    cursor + words before + n.toNat + 2 ≤ capacity := by
  rw [words_append,words] at fits
  omega

/-- Once the production plan is admitted, each saved parent fits after the
preceding parents in the very interval that was scanned. -/
theorem reserved_prefix {l a first limit fuel plan} (ordered : first≤limit)
    (bounded : limit.toNat-first.toNat≤BVE_OCCURRENCE_CAP.toNat) (enough : limit.toNat-first.toNat<fuel)
    (run : sat_positive_parents l a first limit fuel=some (plan,a))
    (admitted : plan.end_≤l.store_cap.toUInt64)
    {before after : List UInt32} {n : UInt32}
    (split : lengths l a first (limit.toNat-first.toNat)=before++n::after) :
    (used l a).toNat+words before+n.toNat+2≤l.store_cap.toNat := by
  obtain ⟨p,scanned,_,cost⟩ := reservation l a first limit fuel ordered bounded enough
  rw [run] at scanned
  obtain rfl : plan=p := congrArg Prod.fst (Option.some.inj scanned)
  apply prefix_fits
  rw [UInt64.le_iff_toNat_le,UInt32.toNat_toUInt64,cost,split] at admitted
  exact admitted

private theorem copied {l a used start n j fuel} (ix : j≤n) (enough : n.toNat-j.toNat<fuel) :
    ∃ b, sat_push_eliminated.loop1 l a used start n j fuel=some (b,n) ∧ b.size=a.size := by
  induction fuel generalizing a j with
  | zero => omega
  | succ fuel ih =>
    by_cases inside : j<n
    · have lt := UInt32.lt_iff_toNat_lt.mp inside
      have next := add_one (j:=j) (by have := n.toNat_lt; omega)
      rw [sat_push_eliminated.loop1]
      simp only [inside,decide_true,if_true]
      obtain ⟨b,run,size⟩ := ih (j:=j+1)
        (a:=a.setIfInBounds ((l.elim_at+used)+j).toNat (a.getD ((l.store_at+start)+j).toNat 0))
        (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
      exact ⟨b,run,by simpa only [Array.size_setIfInBounds] using size⟩
    · have eq := UInt32.le_antisymm ix (UInt32.not_lt.mp inside)
      subst j; exact ⟨a,by simp [sat_push_eliminated.loop1],rfl⟩

private theorem published (a : Array UInt32) (i : Nat) (v : UInt32) (h : i<a.size) :
    (a.setIfInBounds i v).getD i 0=v := by simp [Array.getD_eq_getD_getElem?,h]

/-- The extracted writer succeeds on an admitted next entry, publishing exactly
the cursor predicted by the planner. -/
theorem push_reserved (l : SatLayout) (a : Array UInt32) (c pivot : UInt32) (fuel : Nat)
    (fits : (used l a).toNat+(lengthAt l a c).toNat+2 ≤ l.store_cap.toNat)
    (cell : (l.state_at+ST_ELIM_USED).toNat<a.size) (enough : (lengthAt l a c).toNat<fuel) :
    ∃ b, sat_push_eliminated l a c pivot fuel=some (true,b) ∧ b.size=a.size ∧
      (used l b).toNat=(used l a).toNat+(lengthAt l a c).toNat+2 := by
  let u := used l a
  let n := lengthAt l a c
  let start := a.getD (l.starts_at+c).toNat 0
  let e := u.toUInt64+n.toUInt64+2
  have eNat : e.toNat=u.toNat+n.toNat+2 := by
    have bound := l.store_cap.toNat_lt
    simpa only [e,UInt32.toNat_toUInt64] using
      (entry_end (cursor:=u.toUInt64) (n:=n) (by rw [UInt32.toNat_toUInt64]; change u.toNat+n.toNat+2 ≤ _ at fits; omega))
  have can : e≤l.store_cap.toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [eNat,UInt32.toNat_toUInt64]; exact fits)
  obtain ⟨b,run,sz⟩ := copied (l:=l) (a:=a) (used:=u) (start:=start) (n:=n) (j:=0) UInt32.zero_le
    (by simpa only [UInt32.toNat_zero,Nat.sub_zero] using enough)
  let tail := (b.setIfInBounds ((l.elim_at+u)+n).toNat pivot).setIfInBounds (((l.elim_at+u)+n)+1).toNat n
  let out := tail.setIfInBounds (l.state_at+ST_ELIM_USED).toNat e.toUInt32
  refine ⟨out,?_,by simp only [out,tail,Array.size_setIfInBounds,sz],?_⟩
  · simp only [sat_push_eliminated,sat_state,sat_set,sat_elim_parent_end,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
    change @Option.bind (Array UInt32) (Bool × Array UInt32) (if decide (e≤l.store_cap.toUInt64) then _ else _) _ = _
    rw [if_pos (decide_eq_true can)]
    dsimp only [u, n, start, used, lengthAt] at run
    rw [run]
    change some (decide (e ≤ l.store_cap.toUInt64),out) = _
    rw [decide_eq_true can]
  · have room : (l.state_at+ST_ELIM_USED).toNat<tail.size := by simpa only [tail,Array.size_setIfInBounds,sz] using cell
    have atEnd : used l out=e.toUInt32 := by
      exact published tail _ _ room
    rw [atEnd,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by rw [eNat]; have := l.store_cap.toNat_lt; exact Nat.lt_of_le_of_lt fits this),eNat]

/-- Insufficient space leaves the entire arena unchanged, including the cursor. -/
theorem push_declined (l : SatLayout) (a : Array UInt32) (c pivot : UInt32) (fuel : Nat)
    (short : l.store_cap.toNat < (used l a).toNat+(lengthAt l a c).toNat+2) :
    sat_push_eliminated l a c pivot fuel=some (false,a) := by
  let u := used l a
  let n := lengthAt l a c
  have en := entry_end (cursor:=u.toUInt64) (n:=n) (by rw [UInt32.toNat_toUInt64]; have := u.toNat_lt; have := n.toNat_lt; omega)
  rw [UInt32.toNat_toUInt64] at en
  have denied : ¬u.toUInt64+n.toUInt64+2≤l.store_cap.toUInt64 := by
    rw [UInt64.le_iff_toNat_le,en,UInt32.toNat_toUInt64]
    exact Nat.not_le_of_gt short
  simp only [sat_push_eliminated,sat_state,sat_elim_parent_end,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  change @Option.bind (Array UInt32) (Bool × Array UInt32) (if decide (u.toUInt64+n.toUInt64+2≤l.store_cap.toUInt64) then _ else _) _ = _
  rw [if_neg (fun h => denied (of_decide_eq_true h))]
  change some (decide (u.toUInt64+n.toUInt64+2≤l.store_cap.toUInt64),a)=_
  rw [decide_eq_false denied]

end Oak.SATPropagation.EliminationSpace
