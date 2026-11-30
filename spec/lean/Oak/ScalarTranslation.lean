import Oak.CNFTermRoot

/-! Agreement of a scalar source claim and a lowered claim, given their
Boolean values and trap conditions. The executable checker constructs this
Boolean obligation after reading the checked expressions. -/

set_option autoImplicit false

namespace Oak.ScalarTranslation

open Oak.RupCheck Oak.TseitinCNF Oak.CNFFinalObligation Oak.CNFTermRoot

/-- The source reader tests the high bit with an unsigned threshold and
complements at the two declared widths when the source is negative. -/
theorem signedExtension {src dst : Nat} (x : BitVec src) :
    (if 2 ^ (src - 1) ≤ x.toNat then ~~~((~~~x).setWidth dst) else x.setWidth dst) =
      x.signExtend dst := by
  cases h : x.msb with
  | false =>
    have low := h
    rw [BitVec.msb_eq_decide] at low
    simp [of_decide_eq_false low, BitVec.signExtend_eq_setWidth_of_msb_false h]
  | true =>
    have high := h
    rw [BitVec.msb_eq_decide] at high
    simp [of_decide_eq_true high, BitVec.signExtend_eq_not_setWidth_not_of_msb_true h]

/-- Truncating a sign-extended result recovers the source word for every
ordered pair of widths. -/
theorem truncate_signedExtension {src dst : Nat} (h : src ≤ dst) (x : BitVec src) :
    (x.signExtend dst).truncate src = x := by
  ext i hi
  simp only [BitVec.getElem_setWidth]
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_signExtend]
  simp [hi]

/-- The unsigned round trip used by saturating narrowing detects exactly the
values representable in the destination. -/
theorem unsignedNarrowFits {src dst : Nat} (h : dst ≤ src) (x : BitVec src) :
    (x.truncate dst).zeroExtend src = x ↔ x.toNat < 2 ^ dst := by
  change (x.setWidth dst).setWidth src = x ↔ _
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le h, BitVec.toNat_setWidth]
  constructor
  · intro same
    exact same ▸ Nat.mod_lt x.toNat (Nat.two_pow_pos dst)
  · exact Nat.mod_eq_of_lt

/-- Sign-extending the retained bits detects both bounds of the signed
destination, including its most negative value. -/
theorem signedNarrowFits {src dst : Nat} (hd : 0 < dst) (h : dst ≤ src) (x : BitVec src) :
    (x.truncate dst).signExtend src = x ↔
      -(2 ^ (dst - 1)) ≤ x.toInt ∧ x.toInt < 2 ^ (dst - 1) := by
  constructor
  · intro fits
    have same := congrArg BitVec.toInt fits
    rw [BitVec.toInt_signExtend_of_le h] at same
    rw [← same]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  · rintro ⟨lo, hi⟩
    let y := BitVec.ofInt dst x.toInt
    have wide : y.signExtend src = x := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le h]
      exact BitVec.toInt_ofInt_eq_self hd lo hi
    have low : x.truncate dst = y := by rw [← wide, truncate_signedExtension h]
    rw [low, wide]

/-- Without unsigned wrap, adding cannot decrease the first operand and
subtracting cannot increase it. -/
theorem unsignedAddOverflow {w : Nat} (a b : BitVec w) :
    (a + b).ult a = a.uaddOverflow b := by
  simp only [BitVec.ult_eq_decide, BitVec.uaddOverflow, BitVec.toNat_add, decide_eq_decide]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem unsignedSubOverflow {w : Nat} (a b : BitVec w) :
    a.ult (a - b) = a.usubOverflow b := by
  simp only [BitVec.ult_eq_decide, BitVec.usubOverflow, decide_eq_decide]
  by_cases h : a < b
  · rw [BitVec.toNat_sub_of_lt h]
    have := b.isLt
    rw [BitVec.lt_def] at h
    omega
  · rw [BitVec.toNat_sub_of_le (BitVec.not_lt.mp h)]
    rw [BitVec.lt_def] at h
    omega

/-- For a signed word a negative right operand reverses the expected
direction. When the exact result fits, this follows from integer arithmetic.
When it overflows, the result crosses the sign boundary. -/
theorem signedAddOverflow {w : Nat} (a b : BitVec w) :
    (b.msb ^^ (a + b).slt a) = a.saddOverflow b := by
  cases h : a.saddOverflow b with
  | false =>
    have exactSum := BitVec.toInt_add_of_not_saddOverflow (x := a) (y := b) (by simp [h])
    simp [BitVec.msb_eq_toInt, BitVec.slt, exactSum]
    omega
  | true =>
    rw [BitVec.saddOverflow_eq] at h
    simp only [BitVec.slt, BitVec.msb_eq_toInt] at *
    grind

theorem signedSubOverflow {w : Nat} (a b : BitVec w) :
    (b.msb ^^ a.slt (a - b)) = a.ssubOverflow b := by
  cases h : a.ssubOverflow b with
  | false =>
    have exactSub := BitVec.toInt_sub_of_not_ssubOverflow (x := a) (y := b) (by simp [h])
    simp [BitVec.msb_eq_toInt, BitVec.slt, exactSub]
    omega
  | true =>
    rw [BitVec.ssubOverflow_eq] at h
    simp only [BitVec.slt, BitVec.msb_eq_toInt] at *
    grind

/-- The widened unsigned product exceeds the largest destination value
exactly when the mathematical product overflows. -/
theorem unsignedProductAbove {w : Nat} (a b : BitVec w) :
    ((BitVec.allOnes w).zeroExtend (w * 2)).ult
      (a.zeroExtend (w * 2) * b.zeroExtend (w * 2)) = a.umulOverflow b := by
  have h : w ≤ w * 2 := by omega
  simp only [BitVec.ult_eq_decide, BitVec.umulOverflow, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_mul, BitVec.toNat_setWidth_of_le h, BitVec.toNat_allOnes,
    Nat.mod_eq_of_lt (BitVec.toNat_mul_toNat_lt (x := a) (y := b)), decide_eq_decide]
  have := Nat.two_pow_pos w
  omega

/-- Each signed bound selects the corresponding mathematical overflow. The
in-range arm keeps exactly the low word of the product. -/
theorem signedProductClamp {w : Nat} (a b : BitVec w) :
    let p := a.signExtend (w * 2) * b.signExtend (w * 2)
    (if p.slt ((BitVec.intMin w).signExtend (w * 2)) then BitVec.intMin w
     else if ((BitVec.intMax w).signExtend (w * 2)).slt p then BitVec.intMax w
     else p.truncate w) =
    (if a.toInt * b.toInt < -2 ^ (w - 1) then BitVec.intMin w
     else if 2 ^ (w - 1) ≤ a.toInt * b.toInt then BitVec.intMax w else a * b) := by
  have h : w ≤ w * 2 := by omega
  have low : (a.signExtend (w * 2) * b.signExtend (w * 2)).truncate w = a * b := by
    calc
      _ = (a.signExtend (w * 2)).truncate w * (b.signExtend (w * 2)).truncate w :=
        BitVec.setWidth_mul _ _ h
      _ = _ := by rw [truncate_signedExtension h, truncate_signedExtension h]
  simp only [← BitVec.toInt_mul_toInt_lt_neg_two_pow_iff,
    ← BitVec.two_pow_le_toInt_mul_toInt_iff, low]

/-- A scalar theorem can trap, return false, or return true. -/
def outcome (a : Assignment) (traps : List BoolTerm) (claim : BoolTerm) : Option Bool :=
  if traps.any (fun t => t.eval a) then none else some (claim.eval a)

def anyTrap (traps : List BoolTerm) : BoolTerm :=
  traps.foldl BoolTerm.orTerm (.constant false)

/-- The Boolean obligation used by ScalarTranslationCNF. The total-source
case omits the conditional whose selector would be constant false. -/
def translationClaim (sTraps cTraps : List BoolTerm) (source compiled : BoolTerm) : BoolTerm :=
  let equalValues := BoolTerm.complement (.xorTerm source compiled)
  let defined := cTraps.foldl (fun acc t => .andTerm acc (.complement t)) equalValues
  if sTraps.isEmpty then defined else .iteTerm (anyTrap sTraps) (anyTrap cTraps) defined

private theorem eval_or_fold (a : Assignment) (ts : List BoolTerm) (initial : BoolTerm) :
    (ts.foldl BoolTerm.orTerm initial).eval a =
      (initial.eval a || ts.any (fun t => t.eval a)) := by
  induction ts generalizing initial with
  | nil => simp
  | cons t ts ih => simp [ih, BoolTerm.eval, Bool.or_assoc]

private theorem eval_defined_fold (a : Assignment) (ts : List BoolTerm) (initial : BoolTerm) :
    (ts.foldl (fun acc t => .andTerm acc (.complement t)) initial).eval a =
      (initial.eval a && !(ts.any (fun t => t.eval a))) := by
  induction ts generalizing initial with
  | nil => simp
  | cons t ts ih => simp [ih, BoolTerm.eval, Bool.and_assoc]

theorem translationClaim_iff (a : Assignment) (sTraps cTraps : List BoolTerm)
    (source compiled : BoolTerm) :
    (translationClaim sTraps cTraps source compiled).eval a = true ↔
      outcome a sTraps source = outcome a cTraps compiled := by
  have value : (translationClaim sTraps cTraps source compiled).eval a =
      (if sTraps.any (fun t => t.eval a) then cTraps.any (fun t => t.eval a)
       else !(xor (source.eval a) (compiled.eval a)) && !(cTraps.any (fun t => t.eval a))) := by
    cases sTraps <;> simp [translationClaim, anyTrap, eval_or_fold, eval_defined_fold, BoolTerm.eval]
  rw [value]
  unfold outcome
  cases sTraps.any (fun t => t.eval a) <;> cases cTraps.any (fun t => t.eval a) <;>
    cases source.eval a <;> cases compiled.eval a <;> decide

/-- A checked allocation trace, a supplied encoding of the Boolean obligation,
and either a proven fold or an accepted clause proof suffice for pointwise
agreement on the induced assignment. -/
theorem checked_outcomes {events : List CNFBuilderTrace.AllocationEvent}
    {gates : List RawGate} (trace : CNFBuilderTrace.check events = some gates)
    {sTraps cTraps : List BoolTerm} {source compiled : BoolTerm} {root : Root}
    (encoded : Encodes gates (translationClaim sTraps cTraps source compiled) root)
    (discharged : build [] root = .proven ∨
      ∃ clause, build [] root = .pending clause ∧
        Accepted (databaseOfClauses (builderClauses gates clause)))
    (inputs : Assignment) :
    outcome (evalSequence gates inputs) sTraps source =
      outcome (evalSequence gates inputs) cTraps compiled := by
  let a := evalSequence gates inputs
  apply (translationClaim_iff a sTraps cTraps source compiled).mp
  cases h : (translationClaim sTraps cTraps source compiled).eval a with
  | true => rfl
  | false =>
    exfalso
    have ce : TermCounterexample a [] (translationClaim sTraps cTraps source compiled) := Or.inr h
    rcases discharged with folded | ⟨clause, pending, proof⟩
    · have consistent := evalSequence_gateConsistent (CNFBuilderTrace.check_wellFormed trace) inputs
      exact proven_not_counterexample folded a ((counterexample_iff Forall₂.nil encoded a consistent).mpr ce)
    · exact accepted_unsatisfiable proof a
        ((checkedTrace_models_pending_iff trace inputs Forall₂.nil encoded pending).mpr ce)

end Oak.ScalarTranslation
