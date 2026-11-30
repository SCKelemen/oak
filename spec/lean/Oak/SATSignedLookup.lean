import Oak.SATEnqueue

namespace Oak.SATPropagation.SignedLookup

open SATEnqueue

/-- The three-state word for one polarity of a variable assignment. -/
def encode (assignment literal : UInt32) : UInt32 :=
  if assignment = 0 then 0 else if assignment = 1 + (literal &&& 1) then 1 else 2

/-- Recover the variable assignment represented by the word for a signed literal. -/
def decode (tag literal : UInt32) : UInt32 :=
  if tag = 0 then 0 else if tag = 1 then 1 + (literal &&& 1) else 2 - (literal &&& 1)

def read (l : SatLayout) (m : Array UInt32) (lit : UInt32) : UInt32 :=
  m.getD (l.literal_state_at + lit).toNat 0

def Coherent (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ lit : UInt32, varIndex lit < l.vars.toNat →
    read l m lit = encode (m.getD (l.assign_at.toNat + varIndex lit) 0) lit

private theorem polarity (p : UInt32) : p &&& 1 = 0 ∨ p &&& 1 = 1 := by
  have lo := UInt32.le_iff_toNat_le.mp (UInt32.and_le_right (a:=p) (b:=(1 : UInt32)))
  rw [← UInt32.toNat_inj, ← UInt32.toNat_inj]
  simp at *; omega

private theorem flip (p : UInt32) : ((p ^^^ 1) &&& 1) = (p &&& 1) ^^^ 1 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_and,UInt32.toNat_xor,UInt32.toNat_one,Nat.and_xor_distrib_right,Nat.and_self]

theorem encode_true (a p : UInt32) : encode a p = 1 ↔ a = 1 + (p &&& 1) := by
  rcases polarity p with e | e <;> by_cases z : a = 0 <;> simp [encode,e,z] <;> split <;> simp_all

theorem open_iff (a p : UInt32) : encode a p < 2 ↔ a = 0 ∨ a = 1 + (p &&& 1) := by
  rcases polarity p with e | e <;> by_cases z : a = 0 <;> simp [encode,e,z] <;> split <;> simp_all

theorem decode_encode (a p : UInt32) (valid : a ≤ 2) : decode (encode a p) p = a := by
  have h := UInt32.le_iff_toNat_le.mp valid
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by
    rw [← UInt32.toNat_inj,← UInt32.toNat_inj,← UInt32.toNat_inj]; simp at *; omega
  rcases cases with rfl | rfl | rfl <;> rcases polarity p with e | e <;> simp [encode,decode,e]

@[simp] theorem decode_zero (s p : UInt32) : decode s p = 0 ↔ s = 0 := by
  rcases polarity p with e | e <;> by_cases hz : s=0 <;> by_cases ho : s=1 <;> simp [decode,e,hz,ho]

@[simp] theorem decode_satisfied (s p : UInt32) : decode s p = 1 + (p &&& 1) ↔ s = 1 := by
  rcases polarity p with e | e <;> by_cases hz : s=0 <;> by_cases ho : s=1 <;> simp [decode,e,hz,ho]

theorem oppositeIndex (p : UInt32) : varIndex (p ^^^ 1) = varIndex p := by
  unfold varIndex
  rw [UInt32.toNat_xor,UInt32.toNat_one]
  change (p.toNat ^^^ 1) / 2^1 = p.toNat / 2^1
  rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
  simp [Nat.shiftRight_eq_div_pow]

theorem protectedCells {l : SatLayout} {p : UInt32} {q : Nat} (valid : varIndex p < l.vars.toNat)
    (outside : q < l.literal_state_at.toNat ∨ l.literal_state_at.toNat + 2*l.vars.toNat ≤ q) :
    q ≠ signedSlot l p ∧ q ≠ signedSlot l (p ^^^ 1) := by
  have opp := oppositeIndex p
  unfold varIndex at *
  unfold signedSlot
  omega

theorem address {l : SatLayout} {p : UInt32} (valid : varIndex p < l.vars.toNat)
    (bound : l.literal_state_at.toNat + 2*l.vars.toNat ≤ 2^32) :
    (l.literal_state_at+p).toNat = signedSlot l p := by
  unfold signedSlot varIndex at *
  rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]

/-- The actual extracted enqueue establishes the lookup at both poles and
preserves the previous interpretation for every other variable. -/
theorem enqueue {l m out lit reason fuel} (prior : Coherent l m) (r : Ready l m lit)
    (ran : sat_enqueue l m lit reason fuel = some ((),out)) : Coherent l out := by
  have e := SATEnqueue.of_run r ran
  obtain ⟨valid,room,al,lr,rt,ts,_,nw,tc,cs⟩ := r
  have bound : l.literal_state_at.toNat + 2*l.vars.toNat ≤ 2^32 := by
    change l.state_at.toNat + 5 < 2^32 at nw; omega
  intro p hp
  have addr := address hp bound
  have opp := oppositeIndex lit
  have code : assignedValue lit = 1 + (lit &&& 1) :=
    Option.some.inj (by simpa only [sat_lit_true,Option.pure_def] using (SATEnqueue.literal_true lit 0).1.symm)
  by_cases same : p = lit
  · subst p; rw [read,addr,e.signedTrue,e.assignment,code]
    rcases polarity lit with e | e <;> simp [encode,e]
  by_cases opposite : p = lit ^^^ 1
  · subst p; rw [read,addr,e.signedFalse,opp,e.assignment,code]
    rcases polarity lit with e | e <;> simp [encode,flip,e]
  have varNe : varIndex p ≠ varIndex lit := by
    intro h
    change p.toNat / 2 = lit.toNat / 2 at h
    have odd : ((lit.toNat ^^^ 1)%2 = 1) ↔ lit.toNat%2 ≠ 1 := by simp
    have pn : p.toNat ≠ lit.toNat := fun e => same (UInt32.toNat_inj.mp e)
    have po : p.toNat ≠ (lit ^^^ 1).toNat := fun e => opposite (UInt32.toNat_inj.mp e)
    have hi := oppositeIndex lit
    unfold varIndex at hi
    rw [UInt32.toNat_xor,UInt32.toNat_one] at po hi
    omega
  have pneq : p.toNat ≠ lit.toNat := fun h => same (UInt32.toNat_inj.mp h)
  have oneq : p.toNat ≠ (lit ^^^ 1).toNat := fun h => opposite (UInt32.toNat_inj.mp h)
  have sc := e.frame (signedSlot l p)
  have av := e.frame (l.assign_at.toNat + varIndex p)
  have ol := oppositeIndex lit
  change lit.toNat / 2 < l.vars.toNat at valid
  change p.toNat / 2 < l.vars.toNat at hp
  change (lit ^^^ 1).toNat / 2 = lit.toNat / 2 at ol
  have signed_eq : out[signedSlot l p]? = m[signedSlot l p]? := by
    apply sc <;> dsimp [signedSlot,assignSlot,levelSlot,reasonSlot,trailSlot,countSlot,varIndex] at * <;> omega
  have assignment_eq : out[l.assign_at.toNat+varIndex p]? = m[l.assign_at.toNat+varIndex p]? := by
    apply av <;> dsimp [signedSlot,assignSlot,levelSlot,reasonSlot,trailSlot,countSlot,varIndex] at * <;> omega
  have old := prior p hp
  simpa only [read,addr,Array.getD_eq_getD_getElem?,signed_eq,assignment_eq] using old
end Oak.SATPropagation.SignedLookup
