import Oak.BDDUniqueState

/-! The reference body is the checked BDD intern operation from ac4e0508.
Both versions run against the same source hash and layout definitions. -/
namespace Oak.BDDUnique
open Oak.CNFEmission
namespace Reference
set_option linter.unusedVariables false
def mk.loop1 (l : Layout) (mem : Array UInt32) (v : UInt32) (flip : UInt32) (low : UInt32) (high : UInt32) (h : UInt32) (found : UInt32) : Nat → Option (Array UInt32 × UInt32 × UInt32)
  | 0 => none
  | fuel + 1 => do
    if (found == NONE) then do
      let e : UInt32 := (mem.getD (l.unique_at + h).toNat (0 : UInt32))
      let (mem, h, found) ← (if (e == (0 : UInt32)) then (do
          let count : UInt32 := (mem.getD (l.state_at + STATE_COUNT).toNat (0 : UInt32))
          let (mem, found) ← (if (decide (count >= l.cap)) then (do
              let mem := mem.setIfInBounds (l.state_at + STATE_EXCEEDED).toNat (1 : UInt32)
              let found := (BDD_FALSE ^^^ flip)
              pure (mem, found))
            else (do
              let mem := mem.setIfInBounds (l.var_at + count).toNat v
              let mem := mem.setIfInBounds (l.low_at + count).toNat low
              let mem := mem.setIfInBounds (l.high_at + count).toNat high
              let mem := mem.setIfInBounds (l.unique_at + h).toNat (count + (1 : UInt32))
              let mem := mem.setIfInBounds (l.state_at + STATE_COUNT).toNat (count + (1 : UInt32))
              let found := ((count <<< (1 : UInt32)) ^^^ flip)
              pure (mem, found)))
          pure (mem, h, found))
        else (do
          let n : UInt32 := (e - (1 : UInt32))
          let (h, found) ← (if ((((mem.getD (l.var_at + n).toNat (0 : UInt32)) == v) && ((mem.getD (l.low_at + n).toNat (0 : UInt32)) == low)) && ((mem.getD (l.high_at + n).toNat (0 : UInt32)) == high)) then (do
              let found := ((n <<< (1 : UInt32)) ^^^ flip)
              pure (h, found))
            else (do
              let h := ((h + (1 : UInt32)) &&& l.umask)
              pure (h, found)))
          pure (mem, h, found)))
      mk.loop1 l mem v flip low high h found fuel
    else pure (mem, h, found)

def mk (l : Layout) (mem : Array UInt32) (v : UInt32) (low0 : UInt32) (high0 : UInt32) (fuel : Nat) : Option (UInt32 × Array UInt32) := do
  let (r1, mem) ← (
    if (low0 == high0) then (do
      pure (low0, mem))
    else (do
      let flip : UInt32 := (high0 &&& (1 : UInt32))
      let low : UInt32 := (low0 ^^^ flip)
      let high : UInt32 := (high0 ^^^ flip)
      let r2 ← hash3 v low high fuel
      let h : UInt32 := (r2 &&& l.umask)
      let found : UInt32 := NONE
      let (mem, h, found) ← mk.loop1 l mem v flip low high h found fuel
      pure (found, mem)))
  pure (r1, mem)

end Reference

private abbrev word (base : UInt32) (m : Array UInt32) (n : UInt32) := m.getD (base+n).toNat 0

private theorem matching (mask n x y z v low high : UInt32) (fits : n &&& mask = n) :
    ((((decide ((packed mask (hashWord x y z) n ^^^ hashWord v low high) ≤ mask)) &&
        (x == v)) && (y == low)) && (z == high)) =
      (((x == v) && (y == low)) && (z == high)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨_,xv⟩,yl⟩,zh⟩; exact ⟨⟨xv,yl⟩,zh⟩
  · rintro ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨⟨⟨(split mask (hashWord x y z) n fits).2,rfl⟩,rfl⟩,rfl⟩

private theorem probe {l a b h} (s : State l a b) (idx : h ≤ l.umask) (occupied : entry l a h ≠ 0)
    (v low high : UInt32) :
    let n := entry l a h-1
    let e := entry l b h
    (e &&& l.umask) = n ∧
    ((((decide ((e ^^^ hashWord v low high) ≤ l.umask)) && (word l.var_at b n == v)) &&
        (word l.low_at b n == low)) && (word l.high_at b n == high)) =
      (((word l.var_at a n == v) && (word l.low_at a n == low)) && (word l.high_at a n == high)) := by
  obtain ⟨encoded,fit,varEq,lowEq,highEq⟩ := s.occupied idx occupied
  dsimp only
  change word l.var_at b _ = word l.var_at a _ at varEq
  change word l.low_at b _ = word l.low_at a _ at lowEq
  change word l.high_at b _ = word l.high_at a _ at highEq
  rw [encoded,varEq,lowEq,highEq]
  exact ⟨(split _ _ _ fit).1, matching _ _ _ _ _ _ _ _ fit⟩

private def LoopAgreement (l : Layout) :
    Option (Array UInt32 × UInt32 × UInt32) → Option (Array UInt32 × UInt32 × UInt32) → Prop
  | none, none => True
  | some (a,h,f), some (b,i,g) => State l a b ∧ h=i ∧ f=g
  | _, _ => False

private theorem entryRead (l : Layout) (m : Array UInt32) (h : UInt32) :
    m.getD (l.unique_at+h).toNat 0 = entry l m h := rfl
private theorem countRead (l : Layout) (m : Array UInt32) :
    m.getD (l.state_at+STATE_COUNT).toNat 0 = count l m := rfl

private theorem loops {l a b v flip low high h found fuel} (s : State l a b) (idx : h ≤ l.umask) :
    LoopAgreement l (Reference.mk.loop1 l a v flip low high h found fuel)
      (mk.loop1 l b v flip low high (hashWord v low high) h found fuel) := by
  induction fuel generalizing a b h found with
  | zero => trivial
  | succ f ih =>
    rw [Reference.mk.loop1,mk.loop1]
    by_cases next : found = NONE
    · simp only [next,beq_self_eq_true,if_true]
      by_cases empty : entry l a h = 0
      · have emptyB := (s.empty idx).2 empty
        simp only [entryRead,empty,emptyB,beq_self_eq_true,if_true,countRead,s.countEq]
        by_cases full : l.cap ≤ count l a
        · simp only [full,decide_true,if_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
          exact ih s.exhaust idx
        · simp only [full,decide_false,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
          exact ih (s.insert idx empty (UInt32.not_le.mp full) v low high) idx
      · have ne := mt (s.empty idx).1 empty
        simp only [entryRead,beq_eq_false_iff_ne.mpr empty,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,if_false]
        obtain ⟨node,test⟩ := probe s idx empty v low high
        simp only [entry,readCell,Cell.addr,word] at node test
        simp only [entry,readCell,Cell.addr,node]
        split <;> rename_i oldHit <;> split <;> rename_i newHit <;>
          simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        · exact ih s idx
        · exact False.elim (newHit (test.trans oldHit))
        · exact False.elim (oldHit (test.symm.trans newHit))
        · exact ih s UInt32.and_le_right
    · simp only [beq_eq_false_iff_ne.mpr next,Bool.false_eq_true,if_false,Option.pure_def]
      exact ⟨s,rfl,rfl⟩

/-- The same fuel and source input return the same canonical edge and related
arenas, or both extracted functions exhaust their fuel. -/
def Agreement (l : Layout) : Option (UInt32 × Array UInt32) → Option (UInt32 × Array UInt32) → Prop
  | none, none => True
  | some (x,a), some (y,b) => x=y ∧ State l a b
  | _, _ => False

private def returned (r : Option (Array UInt32 × UInt32 × UInt32)) : Option (UInt32 × Array UInt32) :=
  (r.bind fun t => some (t.2.2,t.1)).bind fun t => some (t.1,t.2)

private theorem results {l old new} (same : LoopAgreement l old new) :
    Agreement l (returned old) (returned new) := by
  cases old with
  | none => cases new <;> first | trivial | contradiction
  | some a =>
    obtain ⟨before,i,u⟩ := a
    cases new with
    | none => contradiction
    | some b =>
      obtain ⟨after,j,w⟩ := b
      exact ⟨same.2.2,same.1⟩

theorem intern {l a b} (s : State l a b) (v low high : UInt32) (fuel : Nat) :
    Agreement l (Reference.mk l a v low high fuel) (mk l b v low high fuel) := by
  rw [Reference.mk,mk]
  by_cases collapse : low=high
  · simp only [collapse,beq_self_eq_true,if_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    exact ⟨rfl,s⟩
  · simp only [beq_eq_false_iff_ne.mpr collapse,Bool.false_eq_true,if_false]
    let flip := high &&& 1
    let x := low ^^^ flip
    let y := high ^^^ flip
    let key := hashWord v x y
    change Agreement l (returned (Reference.mk.loop1 l a v flip x y (key &&& l.umask) NONE fuel))
      (returned (mk.loop1 l b v flip x y key (key &&& l.umask) NONE fuel))
    exact results (loops s UInt32.and_le_right)
end Oak.BDDUnique
