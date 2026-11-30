import Oak.SATEliminationGroup

namespace Oak.SATPropagation.EliminationGroup

open EliminationSpace EliminationPush Backtrack

/-- Active stack words, including previously recorded groups. -/
abbrev stackWords (l : SatLayout) (a : Array UInt32) :=
  SATModel.rawClause a l.elim_at.toNat (used l a).toNat

def Row.encode (pivot : UInt32) (r : Row) := r.data ++ [pivot,r.width]

private theorem raw_append (m : Array UInt32) (base n k : Nat) :
    SATModel.rawClause m base (n+k) = SATModel.rawClause m base n ++ SATModel.rawClause m (base+n) k := by
  simp only [SATModel.rawClause,List.range_add,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

private theorem raw_eq (a b : Array UInt32) (base other n : Nat)
    (eq : ∀ i, i<n → a.getD (base+i) 0=b.getD (other+i) 0) :
    SATModel.rawClause a base n=SATModel.rawClause b other n := by
  apply List.map_congr_left
  intro i hi; exact eq _ (List.mem_range.mp hi)

private theorem below {l a c} (g : Geometry l a) (live : c.toNat<l.clause_cap.toNat) : lockAddr l c<l.elim_at.toNat := by
  have := g.locks; have := g.stack; have := g.noWrap
  rw [lockAddr,addAddr _ _ (by omega)]
  omega

/-- One pushed row appends precisely its original words, then the supplied
pivot and its width. The lock store leaves those words alone. -/
theorem Step.stack {l a out pivot c} (s : Step l a out pivot c) (g : Geometry l a.size)
    (live : c.toNat<l.clause_cap.toNat) :
    stackWords l out = stackWords l a ++ (row l a c).encode pivot := by
  have cursor := s.cursor g live
  obtain ⟨b,h,rfl⟩ := s.pushed
  have low := below g live
  have limit := h.fits
  have away (i : Nat) : (mark l b c).getD (l.elim_at.toNat+i) 0 = b.getD (l.elim_at.toNat+i) 0 :=
    readAway _ (by omega)
  unfold stackWords
  rw [cursor,raw_append,raw_append]
  have orig : SATModel.rawClause (mark l b c) l.elim_at.toNat (used l a).toNat =
      SATModel.rawClause a l.elim_at.toNat (used l a).toNat := by
    apply raw_eq
    intro i hi
    exact (away i).trans (h.old_stack g.toPhysical i hi)
  have payload : SATModel.rawClause (mark l b c) (dst l a) (lengthAt l a c).toNat =
      (row l a c).data := by
    apply raw_eq
    intro i hi
    rw [mark,readAway _ (by unfold dst; omega)]
    exact h.words i hi
  have pivotw : (mark l b c).getD (dst l a+(lengthAt l a c).toNat) 0=pivot :=
    (readAway _ (by unfold dst;omega)).trans h.pivotAt
  have widthw : (mark l b c).getD (dst l a+(lengthAt l a c).toNat+1) 0=lengthAt l a c :=
    (readAway _ (by unfold dst;omega)).trans h.widthAt
  rw [orig,payload]
  change (_ ++ _) ++ [(mark l b c).getD (l.elim_at.toNat+((used l a).toNat+(lengthAt l a c).toNat)+0) 0,
    (mark l b c).getD (l.elim_at.toNat+((used l a).toNat+(lengthAt l a c).toNat)+1) 0] = _
  simp only [dst,Nat.add_assoc] at pivotw widthw
  simp only [Nat.add_zero,Nat.add_assoc,pivotw,widthw,Row.encode,List.append_assoc,row]

/-- The final physical stack is exactly the original prefix followed by the
encoded selected rows in original occurrence order. -/
theorem Recorded.stack {l pivot a rs out} (trace : Recorded l pivot a rs out) (g : Geometry l a.size) :
    stackWords l out=stackWords l a ++ rs.flatMap (Row.encode pivot) := by
  induction trace with
  | nil => simp
  | cons valid step _ ih =>
    rw [ih (step.size ▸ g),step.stack g valid]
    simp only [List.flatMap_cons,List.append_assoc]

/-- All cells outside the appended interval, the cursor, and the lock
of an actually saved row retain their initial word. -/
theorem Recorded.frame {l pivot a rs out} (trace : Recorded l pivot a rs out) (g : Geometry l a.size)
    (q : Nat) (cursor : q≠cursorAt l) (locks : ∀ r ∈ rs, q≠lockAddr l r.id)
    (outside : q<dst l a ∨ dst l out≤q) : out.getD q 0=a.getD q 0 := by
  induction trace with
  | nil => rfl
  | @cons a b out c rest valid step remainder ih =>
    have gb : Geometry l b.size := step.size ▸ g
    have first := step.cursor g valid
    have later := remainder.cursor gb
    have from_ : dst l a≤dst l b := by unfold dst;omega
    have end_ : dst l b≤dst l out := by unfold dst;omega
    rw [ih gb (fun r hr => locks r (List.mem_cons_of_mem _ hr)) (by omega)]
    obtain ⟨tmp,h,rfl⟩ := step.pushed
    have elsewhere : lockAddr l c≠q := Ne.symm (locks (row l a c) List.mem_cons_self)
    rw [mark,readAway _ elsewhere]
    apply h.frame _ cursor
    unfold dst at *; omega

/-- Every saved clause finishes marked, while every other indexed lock
equals its original value. -/
theorem Recorded.lock {l pivot a rs out} (trace : Recorded l pivot a rs out) (g : Geometry l a.size)
    (d : UInt32) (valid : d.toNat<l.clause_cap.toNat) :
    lockAt l out d = if d ∈ rs.map Row.id then 2 else lockAt l a d := by
  induction trace with
  | nil => simp
  | @cons a b out c rest live step _ ih =>
    rw [ih (step.size ▸ g)]
    obtain ⟨tmp,h,rfl⟩ := step.pushed
    have newLock : lockAt l (mark l tmp c) d = if d=c then 2 else lockAt l a d := by
      have hc := EliminationGroup.below g live
      have hd := EliminationGroup.below g valid
      have limit := g.locks; have stk := g.stack; have nw := g.noWrap; have cap := g.cursor
      have addc : lockAddr l c=l.lock_at.toNat+c.toNat := addAddr _ _ (by omega)
      have addd : lockAddr l d=l.lock_at.toNat+d.toNat := addAddr _ _ (by omega)
      change (tmp.setIfInBounds (lockAddr l c) 2).getD (lockAddr l d) 0=_
      rw [readWrite _ _ _ _ (by rw [h.size];omega),h.before_stack g.toPhysical _ hd,addc,addd]
      by_cases same : d=c
      · subst d; simp
      · have ne : d.toNat ≠ c.toNat := fun eq => same (UInt32.toNat_inj.mp eq)
        simp only [Nat.add_left_cancel_iff,if_neg ne,if_neg same]
        change _=a.getD (lockAddr l d) 0
        rw [addd]
    rw [newLock]
    simp only [List.map_cons,row,List.mem_cons]
    by_cases earlier : d∈rest.map Row.id <;> by_cases same : d=c <;> simp [earlier,same]

end Oak.SATPropagation.EliminationGroup
