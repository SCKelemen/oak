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

theorem open_iff (a p : UInt32) : encode a p < 2 ↔ a = 0 ∨ a = 1 + (p &&& 1) := by
  unfold encode
  bv_decide

theorem decode_encode (a p : UInt32) (valid : a ≤ 2) : decode (encode a p) p = a := by
  unfold encode decode
  bv_decide

@[simp] theorem decode_zero (s p : UInt32) : decode s p = 0 ↔ s = 0 := by
  unfold decode; bv_decide

@[simp] theorem decode_satisfied (s p : UInt32) : decode s p = 1 + (p &&& 1) ↔ s = 1 := by
  unfold decode; bv_decide

theorem oppositeIndex (p : UInt32) : varIndex (p ^^^ 1) = varIndex p := by
  unfold varIndex
  rw [UInt32.toNat_xor,UInt32.toNat_one]
  change (p.toNat ^^^ 1) / 2^1 = p.toNat / 2^1
  rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
  simp [Nat.shiftRight_eq_div_pow]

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
    unfold encode; bv_decide
  by_cases opposite : p = lit ^^^ 1
  · subst p; rw [read,addr,e.signedFalse,opp,e.assignment,code]
    unfold encode; bv_decide
  have varNe : varIndex p ≠ varIndex lit := by
    intro h
    have hw : p >>> (1 : UInt32) = lit >>> (1 : UInt32) := by
      apply UInt32.toNat_inj.mp
      simpa only [UInt32.toNat_shiftRight,UInt32.toNat_one,Nat.shiftRight_eq_div_pow, Nat.reducePow] using h
    bv_decide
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
