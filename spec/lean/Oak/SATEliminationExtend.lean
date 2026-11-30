import Oak.SATBacktrackHeap
import Oak.SATEliminationReplay

/-! Source-level facts about the returning `sat_extend` word loops. -/
namespace Oak.SATPropagation.EliminationExtend

open Backtrack

/-- The production representation uses 1 for false and 2 for true.
Earlier eliminated variables and unassigned variables both start false. -/
def initialWord (w : UInt32) : UInt32 := if w = SAT_ELIMINATED ∨ w = 0 then 1 else w

private abbrev initializedCell (m : Array UInt32) (q : Nat) :=
  if m.getD q 0 = SAT_ELIMINATED ∨ m.getD q 0 = 0 then m.setIfInBounds q 1 else m

private theorem initialized_read (m : Array UInt32) (i q : Nat) (bound : i<m.size) :
    (initializedCell m i).getD q 0 = if q=i then initialWord (m.getD q 0) else m.getD q 0 := by
  by_cases modify : m.getD i 0 = SAT_ELIMINATED ∨ m.getD i 0 = 0
  · rw [initializedCell,if_pos modify,readWrite _ _ _ _ bound]
    by_cases same : q=i
    · subst q; rw [if_pos rfl,if_pos rfl,initialWord,if_pos modify]
    · rw [if_neg same,if_neg same]
  · rw [initializedCell,if_neg modify]
    by_cases same : q=i
    · subst q; rw [if_pos rfl,initialWord,if_neg modify]
    · rw [if_neg same]

private theorem initStep {l : SatLayout} {m : Array UInt32} {v : UInt32} (fuel : Nat)
    (inside : v < l.vars) (space : (l.assign_at+v).toNat < m.size) :
    sat_extend.loop1 l m v (fuel+1) =
      sat_extend.loop1 l (initializedCell m (l.assign_at+v).toNat) (v+1) fuel := by
  rw [sat_extend.loop1]
  simp only [inside,decide_true,ite_true,bind,Option.bind,Option.pure_def]
  by_cases elim : m.getD (l.assign_at+v).toNat 0 = SAT_ELIMINATED
  · simp only [beq_iff_eq,elim,ite_true,initializedCell,true_or,readWrite _ _ _ _ space]
    rfl
  · simp only [beq_iff_eq,elim,ite_false,initializedCell,false_or]
    by_cases zero : m.getD (l.assign_at+v).toNat 0 = 0 <;> simp only [zero,ite_true,ite_false]

/-- The extracted initialization loop transforms exactly the allocated
assignment words from its starting index to the end. All other physical
words, including the entire encoded parent stack, are preserved. -/
theorem initialize_frame {l : SatLayout} {m out : Array UInt32} {v doneAt : UInt32} {fuel : Nat}
    (room : l.assign_at.toNat+l.vars.toNat≤m.size)
    (nowrap : l.assign_at.toNat+l.vars.toNat≤2^32)
    (run : sat_extend.loop1 l m v fuel = some (out,doneAt)) :
    ∀ q, out.getD q 0 =
      if l.assign_at.toNat+v.toNat ≤ q ∧ q < l.assign_at.toNat+l.vars.toNat
      then initialWord (m.getD q 0) else m.getD q 0 := by
  induction fuel generalizing m v with
  | zero => simp [sat_extend.loop1] at run
  | succ f ih =>
    by_cases live : v<l.vars
    · have lt := UInt32.lt_iff_toNat_lt.mp live
      have addr := addAddr l.assign_at v (by omega)
      have one : (v+1).toNat=v.toNat+1 := addAddr v 1 (by have := l.vars.toNat_lt; change v.toNat+1<2^32; omega)
      rw [initStep f live (by rw [addr];omega)] at run
      have size : (initializedCell m (l.assign_at+v).toNat).size=m.size := by
        unfold initializedCell; split <;> simp
      intro q
      rw [ih (size ▸ room) run q,one,initialized_read _ _ _ (by rw [addr];omega),addr]
      by_cases pos : q=l.assign_at.toNat+v.toNat
      · subst q; rw [if_neg (by omega),if_pos rfl,if_pos (by omega)]
      · simp only [if_neg pos]
        have iff : (l.assign_at.toNat+(v.toNat+1)≤q ∧ q<l.assign_at.toNat+l.vars.toNat) ↔
          (l.assign_at.toNat+v.toNat≤q ∧ q<l.assign_at.toNat+l.vars.toNat) := by omega
        exact ite_congr (propext iff) (fun _ => rfl) (fun _ => rfl)
    · simp only [sat_extend.loop1,live,decide_false,Bool.false_eq_true,ite_false,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      intro q
      have stop := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp live)
      rw [if_neg (by omega)]

/-- An initially eliminated variable decodes to false at the boundary
where the actual packed-stack reconstruction begins. -/
theorem eliminated_starts_false {l m out doneAt fuel} (x : Nat) (hx : x<l.vars.toNat)
    (room : l.assign_at.toNat+l.vars.toNat≤m.size) (nowrap : l.assign_at.toNat+l.vars.toNat≤2^32)
    (run : sat_extend.loop1 l m 0 fuel = some (out,doneAt))
    (eliminated : m.getD (l.assign_at.toNat+x) 0=SAT_ELIMINATED) :
    out.getD (l.assign_at.toNat+x) 0 = 1 := by
  rw [initialize_frame room nowrap run,if_pos (by simp [hx]),initialWord,if_pos (Or.inl eliminated)]

private theorem scan_finishes (l : SatLayout) (m : Array UInt32) (width first : UInt32)
    (f : Nat) (s : Bool) (j : UInt32) (enough : width.toNat - j.toNat < f) :
    ∃ pair, sat_extend.loop3 l m width first s j f = some pair := by
  induction f generalizing s j with
  | zero => omega
  | succ f ih =>
    rw [sat_extend.loop3]
    cases s
    · by_cases live : j < width
      · have before := UInt32.lt_iff_toNat_lt.mp live
        have next : (j+1).toNat = j.toNat+1 := addAddr j 1 (by have := width.toNat_lt; change j.toNat+1<2^32; omega)
        simp only [live,decide_true,Bool.not_false,Bool.and_self,ite_true,sat_lit_true,bind,
          Option.bind,Option.pure_def]
        exact ih _ _ (by rw [next]; omega)
      · simp [live]
    · simp

/-- Physical words in a well-formed parent record ending at `stop`.
The payload is followed by a pivot word and its length. -/
structure Entry (l : SatLayout) (m : Array UInt32) (first width pivot stop : UInt32) : Prop where
  length : first.toNat + width.toNat + 2 = stop.toNat
  capacity : l.elim_at.toNat + stop.toNat ≤ m.size
  nowrap : l.elim_at.toNat + stop.toNat < 2^32
  widthAt : m.getD (l.elim_at.toNat + stop.toNat - 1) 0 = width
  pivotAt : m.getD (l.elim_at.toNat + stop.toNat - 2) 0 = pivot
  assignEnd : l.assign_at.toNat + l.vars.toNat ≤ m.size
  assignNoWrap : l.assign_at.toNat + l.vars.toNat ≤ 2^32
  pivotBound : (pivot/2).toNat < l.vars.toNat
  variables : ∀ i : Fin width.toNat,
    (m.getD (l.elim_at.toNat+first.toNat+i.val) 0 / 2).toNat < l.vars.toNat

/-- The source scan's clause and assignment loads are real in-bounds
addresses for every payload index, including any early stopping point. -/
theorem Entry.scan_addresses {l m first width pivot stop} (e : Entry l m first width pivot stop)
    (j : UInt32) (inside : j < width) :
    let at_ := ((l.elim_at+first)+j).toNat
    let word := m.getD at_ 0
    at_ < m.size ∧ (l.assign_at+word/2).toNat < m.size := by
  have hlen := e.length
  have hj := UInt32.lt_iff_toNat_lt.mp inside
  have cap := e.capacity
  have nowrap := e.nowrap
  have start := addAddr l.elim_at first (by omega)
  have index := addAddr (l.elim_at+first) j (by rw [start];omega)
  dsimp only
  rw [index,start]
  have var := e.variables ⟨j.toNat,hj⟩
  dsimp only at var
  have vn := e.assignNoWrap
  have vb := e.assignEnd
  rw [addAddr l.assign_at _ (by omega)]
  exact ⟨by omega,by omega⟩

private theorem set_current (m : Array UInt32) (q : Nat) :
    m.setIfInBounds q (m.getD q 0) = m := by
  by_cases h : q < m.size
  · simp [Array.setIfInBounds,h,Array.getD_eq_getD_getElem?]
  · simp [Array.setIfInBounds,h]

/-- One returning physical step over a negative entry is identical to
continuing at its predecessor in precisely the same arena. The remaining
fuel on the right accounts for the outer source iteration. -/
theorem skip_negative_entry {l m first width pivot stop f}
    (entry : Entry l m first width pivot stop) (enough : width.toNat < f)
    (negative : pivot &&& 1 = 0)
    (initial : m.getD (l.assign_at + pivot / 2).toNat 0 = 1) :
    sat_extend.loop2 l m stop (f+1) = sat_extend.loop2 l m first f := by
  have len := entry.length
  have header : (2 : UInt32) ≤ stop := UInt32.le_iff_toNat_le.mpr (by change 2≤stop.toNat; omega)
  have addr := addAddr l.elim_at stop entry.nowrap
  have off (k : UInt32) (hk : k.toNat ≤ stop.toNat) :
      ((l.elim_at+stop)-k).toNat = l.elim_at.toNat+stop.toNat-k.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [addr];omega)),addr]
  have pos : stop - 2 - width = first := by
    apply UInt32.toNat_inj.mp
    have sub := UInt32.toNat_sub_of_le _ _ header
    have fit : width ≤ stop-2 := UInt32.le_iff_toNat_le.mpr (by rw [sub]; change _≤stop.toNat-2; omega)
    rw [UInt32.toNat_sub_of_le _ _ fit,sub]
    change stop.toNat-2-width.toNat=first.toNat; omega
  have w := off 1 (by change 1≤stop.toNat; omega)
  have p := off 2 (by change 2≤stop.toNat; omega)
  change ((l.elim_at+stop)-1).toNat = l.elim_at.toNat+stop.toNat-1 at w
  change ((l.elim_at+stop)-2).toNat = l.elim_at.toNat+stop.toNat-2 at p
  obtain ⟨⟨s,j⟩,scan⟩ := scan_finishes l m width first f false 0 (by simpa using enough)
  rw [sat_extend.loop2]
  simp only [header,decide_true,ite_true,w,p,entry.widthAt,entry.pivotAt,pos,scan,bind,
    Option.bind,Option.pure_def]
  cases s
  · have same : m.setIfInBounds (l.assign_at+pivot/2).toNat 1 = m := initial ▸ set_current m _
    simp only [Bool.false_eq_true,ite_false,sat_lit_true,negative,UInt32.add_zero,
      Option.pure_def,same]
  · rfl


/-- A contiguous suffix of packed records for a single eliminated pivot.
Each record's width fits the fuel available to all of its literal scans. -/
inductive ParentSuffix (l : SatLayout) (m : Array UInt32) (first pivot : UInt32) (f : Nat) :
    UInt32 → Nat → Prop
  | empty : ParentSuffix l m first pivot f first 0
  | push {prev stop width n} : ParentSuffix l m first pivot f prev n →
      Entry l m prev width pivot stop → width.toNat < f →
      ParentSuffix l m first pivot f stop (n+1)

/-- A whole consecutive negative parent group can be skipped in one jump.
The next invocation sees every original word and the original predecessor
cursor. The two sides have the same fuel to process earlier groups. -/
theorem skip_negative_suffix {l m first pivot stop f n}
    (suffix : ParentSuffix l m first pivot f stop n) (negative : pivot &&& 1 = 0)
    (initial : m.getD (l.assign_at + pivot / 2).toNat 0 = 1) :
    sat_extend.loop2 l m stop (f+n) = sat_extend.loop2 l m first f := by
  induction suffix with
  | empty => rfl
  | push rest entry small ih =>
    rw [Nat.add_succ,skip_negative_entry entry (by omega) negative initial,ih]

/-- The stored assignment check for skipping a negative group follows from
the actual initializer whenever the original pivot was marked eliminated. -/
theorem initialized_skip {l m initialized doneAt initFuel first pivot stop f n}
    (init : sat_extend.loop1 l m 0 initFuel = some (initialized,doneAt))
    (room : l.assign_at.toNat+l.vars.toNat≤m.size) (nowrap : l.assign_at.toNat+l.vars.toNat≤2^32)
    (inside : (pivot/2).toNat < l.vars.toNat)
    (eliminated : m.getD (l.assign_at.toNat+(pivot/2).toNat) 0 = SAT_ELIMINATED)
    (suffix : ParentSuffix l initialized first pivot f stop n) (negative : pivot &&& 1 = 0) :
    sat_extend.loop2 l initialized stop (f+n) = sat_extend.loop2 l initialized first f := by
  apply skip_negative_suffix suffix negative
  rw [addAddr _ _ (by omega)]
  exact eliminated_starts_false _ inside room nowrap init eliminated

end Oak.SATPropagation.EliminationExtend
