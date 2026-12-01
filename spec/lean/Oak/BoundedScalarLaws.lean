import Oak.BoundedScalarModel

namespace Oak.BoundedScalarLaws
open BoundedLawsExtracted

private theorem beqBool (p q : Bool) : (p == q) = true ↔ (p = true ↔ q = true) := by
  cases p <;> cases q <;> decide
private theorem falseBool (p : Bool) : p = false ↔ ¬p = true := by cases p <;> decide

private theorem models_zero (v : Mask) : ¬models 0 v := by
  rintro ⟨i, hi, _⟩
  simp [has, zero_bit] at hi

private theorem models_any (v : Mask) : models 1 v :=
  ⟨0, rfl, by simp [fits]⟩

theorem holdsUnion (a b v : UInt8) : holds (a ||| b) v = (holds a v || holds b v) := by
  apply Bool.eq_iff_iff.mpr
  simp [holds_spec, union_models]

theorem holdsProduct (a b v : UInt8) : holds (product a b) v = (holds a v && holds b v) := by
  apply Bool.eq_iff_iff.mpr
  simp [holds_spec, product_models]

-- Evaluate exactly the source calls and its short-circuit Boolean connectives.
set_option linter.unusedSimpArgs false in
macro "law" fn:ident : tactic => `(tactic|
  (unfold $fn:ident; simp [BoundedLawsExtracted.dnf_union, BoundedLawsExtracted.dnf_any,
    BoundedLawsExtracted.dnf_never, BoundedLawsExtracted.dnf_equiv,
    decideRun, holdsRun, productRun, witnessRun, coverRun, coveredRun, mergeSome,
    pure, bind, Option.bind, beqBool, -Bool.not_eq_true, falseBool, accepts_spec, holds_spec, union_models,
    product_models, holdsUnion, holdsProduct, models_zero, models_any, entails]) )

theorem dnf_union_denotes (a b v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_union_denotes a b v (fuel + 9) = some true := by
  law BoundedLawsExtracted.dnf_union_denotes

theorem dnf_product_denotes (a b v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_product_denotes a b v (fuel + 9) = some true := by
  law BoundedLawsExtracted.dnf_product_denotes

theorem decide_sound (a b v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.decide_sound a b v (fuel + 9) = some true := by
  law BoundedLawsExtracted.decide_sound
  grind

theorem decide_complete (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.decide_complete a b (fuel + 9) = some true := by
  by_cases h : accepts a b = true
  · simp [BoundedLawsExtracted.decide_complete, decideRun, h]
  · have hw := witness_models a b h
    have hl := (holds_spec a _).mpr hw.1
    have hr : holds b (witness a b) = false := (falseBool _).mpr (fun hb => hw.2 ((holds_spec _ _).mp hb))
    have hn := (falseBool _).mpr h
    simp [BoundedLawsExtracted.decide_complete, decideRun, holdsRun, witnessRun, hn, hl, hr]

theorem subtype_refl (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.subtype_refl a fuel = some true := by
  law BoundedLawsExtracted.subtype_refl <;> grind

theorem subtype_trans (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.subtype_trans a b c fuel = some true := by
  law BoundedLawsExtracted.subtype_trans <;> grind

theorem bottom_le (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.bottom_le a fuel = some true := by
  law BoundedLawsExtracted.bottom_le <;> grind

theorem le_top (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.le_top a fuel = some true := by
  law BoundedLawsExtracted.le_top <;> grind

theorem le_join_left (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.le_join_left a b fuel = some true := by
  law BoundedLawsExtracted.le_join_left <;> grind

theorem le_join_right (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.le_join_right a b fuel = some true := by
  law BoundedLawsExtracted.le_join_right <;> grind

theorem join_least (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_least a b c fuel = some true := by
  law BoundedLawsExtracted.join_least <;> grind

theorem meet_le_left (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_le_left a b (fuel + 9) = some true := by
  law BoundedLawsExtracted.meet_le_left <;> grind

theorem meet_le_right (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_le_right a b (fuel + 9) = some true := by
  law BoundedLawsExtracted.meet_le_right <;> grind

theorem meet_greatest (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_greatest a b c (fuel + 9) = some true := by
  law BoundedLawsExtracted.meet_greatest <;> grind

theorem join_comm (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_comm a b fuel = some true := by
  law BoundedLawsExtracted.join_comm <;> grind

theorem join_assoc (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_assoc a b c fuel = some true := by
  law BoundedLawsExtracted.join_assoc <;> grind

theorem join_idem (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_idem a fuel = some true := by
  law BoundedLawsExtracted.join_idem <;> grind

theorem meet_idem (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_idem a (fuel + 9) = some true := by
  law BoundedLawsExtracted.meet_idem <;> grind

theorem join_bottom (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_bottom a fuel = some true := by
  law BoundedLawsExtracted.join_bottom <;> grind

theorem join_top (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_top a fuel = some true := by
  law BoundedLawsExtracted.join_top <;> grind

theorem join_absorption (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_absorption a b (fuel + 9) = some true := by
  law BoundedLawsExtracted.join_absorption <;> grind

theorem meet_absorption (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_absorption a b (fuel + 9) = some true := by
  law BoundedLawsExtracted.meet_absorption <;> grind

end Oak.BoundedScalarLaws
