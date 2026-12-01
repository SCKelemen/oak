import Oak.BoundedScalarModel

/-! All 30 scalar laws use the original checked Oak bodies and parameter widths.
Sequential helper calls share fuel. The nested valuation scan in `dnf_contained`
needs eight more fuel than a single loop. -/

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
local macro "eval_law" fn:ident : tactic => `(tactic|
  (unfold $fn:ident; simp [BoundedLawsExtracted.dnf_union, BoundedLawsExtracted.dnf_any,
    BoundedLawsExtracted.dnf_never, BoundedLawsExtracted.dnf_equiv,
    decideRun, holdsRun, productRun, witnessRun, coverRun, coveredRun, mergeSome,
    pure, bind, Option.bind, beqBool, -Bool.not_eq_true, falseBool, accepts_spec, holds_spec, union_models,
    product_models, holdsUnion, holdsProduct, models_zero, models_any, entails]) )

theorem dnf_union_denotes (a b v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_union_denotes a b v (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.dnf_union_denotes

theorem dnf_product_denotes (a b v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_product_denotes a b v (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.dnf_product_denotes

theorem decide_sound (a b v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.decide_sound a b v (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.decide_sound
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
  eval_law BoundedLawsExtracted.subtype_refl <;> grind

theorem subtype_trans (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.subtype_trans a b c fuel = some true := by
  eval_law BoundedLawsExtracted.subtype_trans <;> grind

theorem bottom_le (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.bottom_le a fuel = some true := by
  eval_law BoundedLawsExtracted.bottom_le <;> grind

theorem le_top (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.le_top a fuel = some true := by
  eval_law BoundedLawsExtracted.le_top <;> grind

theorem le_join_left (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.le_join_left a b fuel = some true := by
  eval_law BoundedLawsExtracted.le_join_left <;> grind

theorem le_join_right (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.le_join_right a b fuel = some true := by
  eval_law BoundedLawsExtracted.le_join_right <;> grind

theorem join_least (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_least a b c fuel = some true := by
  eval_law BoundedLawsExtracted.join_least <;> grind

theorem meet_le_left (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_le_left a b (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_le_left <;> grind

theorem meet_le_right (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_le_right a b (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_le_right <;> grind

theorem meet_greatest (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_greatest a b c (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_greatest <;> grind

theorem join_comm (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_comm a b fuel = some true := by
  eval_law BoundedLawsExtracted.join_comm <;> grind

theorem join_assoc (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_assoc a b c fuel = some true := by
  eval_law BoundedLawsExtracted.join_assoc <;> grind

theorem join_idem (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_idem a fuel = some true := by
  eval_law BoundedLawsExtracted.join_idem <;> grind

theorem meet_idem (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_idem a (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_idem <;> grind

theorem join_bottom (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_bottom a fuel = some true := by
  eval_law BoundedLawsExtracted.join_bottom <;> grind

theorem join_top (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_top a fuel = some true := by
  eval_law BoundedLawsExtracted.join_top <;> grind

theorem join_absorption (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.join_absorption a b (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.join_absorption <;> grind

theorem meet_absorption (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_absorption a b (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_absorption <;> grind

theorem clause_merge_denotes (a b v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.clause_merge_denotes a b v fuel = some true := by
  simp [BoundedLawsExtracted.clause_merge_denotes, clause_merge, clause_holds, bind, pure,
    Option.bind, mergeSome]
  apply Bool.eq_iff_iff.mpr
  simp [subset_word, or_has]
  grind

private theorem product_ext (a b : UInt8) (h : ∀ i, has a i ↔ has b i) : a = b :=
  word_ext fun i => Bool.eq_iff_iff.mpr (h i)

theorem meet_comm (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_comm a b (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_comm
  apply product_ext
  intro k
  simp only [product_has]
  constructor <;> rintro ⟨i, j, hi, hj, hjk⟩ <;> exact ⟨j, i, hj, hi, BitVec.or_comm j i ▸ hjk⟩

theorem meet_assoc (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_assoc a b c (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_assoc
  apply product_ext
  intro k
  simp only [product_has]
  constructor
  · rintro ⟨_, l, ⟨i, j, hi, hj, rfl⟩, hl, rfl⟩
    exact ⟨i, j ||| l, hi, ⟨j, l, hj, hl, rfl⟩, (BitVec.or_assoc ..).symm⟩
  · rintro ⟨i, _, hi, ⟨j, l, hj, hl, rfl⟩, rfl⟩
    exact ⟨i ||| j, l, ⟨i, j, hi, hj, rfl⟩, hl, BitVec.or_assoc ..⟩

private theorem has_any : ∀ k : Mask, has 1 k ↔ k = 0 := by unfold has; decide +kernel

theorem meet_top (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_top a (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_top
  apply product_ext
  simp [product_has, has_any]

theorem meet_bottom (a : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.meet_bottom a (fuel + 9) = some true := by
  eval_law BoundedLawsExtracted.meet_bottom
  apply product_ext
  intro i
  have no (j : Mask) : ¬has 0 j := by simp [has, zero_bit]
  simp [product_has, no]

private theorem source_index : ∀ v : BitVec 8,
    ((UInt8.ofBitVec v) &&& 7).toUInt32 = (low ⟨v⟩).toNat.toUInt32 := by decide +kernel

private theorem hasRun (a v : UInt8) (fuel : Nat) :
    dnf_has a (v.toUInt32 &&& 7) fuel = some (bit a (low v)) := by
  have hi : v.toUInt32 &&& 7 = (low v).toNat.toUInt32 := by simpa using source_index v.toBitVec
  rw [hi]
  exact congrArg some (source_bit a.toBitVec (low v))

theorem dnf_covered_exact (a v : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_covered_exact a v (fuel + 9) = some true := by
  simp [BoundedLawsExtracted.dnf_covered_exact, coverRun, hasRun, coveredRun]
  apply Bool.eq_iff_iff.mpr
  exact (cover_table a.toBitVec (low v)).trans (holds_spec a v).symm

private theorem low_le (c : UInt8) : (low c).toNat.toUInt8 ≤ c := by
  obtain ⟨v⟩ := c
  revert v
  decide +kernel

theorem dnf_countermodel_first (a b c : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.dnf_countermodel_first a b c (fuel + 9) = some true := by
  by_cases hc : has a (low c)
  · by_cases hb : models b (low c)
    · have h := (holds_spec b c).mpr hb
      simp [BoundedLawsExtracted.dnf_countermodel_first, witnessRun, hasRun, coveredRun, h,
        pure, bind, Option.bind]
    · have failed := (uncovered_has a b (low c)).mpr ⟨hc, hb⟩
      have h := earliest (a &&& ~~~cover b).toBitVec (low c) failed
      have cmp : witness a b ≤ c := (witness_eq a b).symm ▸ UInt8.le_trans h (low_le c)
      simp [BoundedLawsExtracted.dnf_countermodel_first, witnessRun, hasRun, cmp]
  · have off : bit a (low c) = false := (falseBool _).mpr hc
    simp [BoundedLawsExtracted.dnf_countermodel_first, witnessRun, hasRun, off]

private def contained (a b : UInt8) : Bool :=
  masks.all fun k => !holds a k.toNat.toUInt8 || holds b k.toNat.toUInt8

private theorem containedRun (a b : UInt8) (fuel : Nat) :
    dnf_contained a b (fuel + 17) = some (contained a b) := by
  simp [dnf_contained, dnf_contained.loop1, holdsRun, contained, masks, Bool.and_assoc,
    bind, pure, Option.bind, mergeSome]

theorem decide_is_containment (a b : UInt8) (fuel : Nat) :
    BoundedLawsExtracted.decide_is_containment a b (fuel + 17) = some true := by
  simp [BoundedLawsExtracted.decide_is_containment, decideRun, containedRun]
  apply Bool.eq_iff_iff.mpr
  simp [accepts_spec, entails, contained, List.all_eq_true, mask_mem, -Bool.not_eq_true,
    falseBool, holds_spec, low_val]
  grind

end Oak.BoundedScalarLaws
