import Oak.BoundedScalarLaws
import Lean

open Oak.BoundedScalarLaws

-- Eight iterations and one exit check. The contained-DNF loop also runs the
-- full valuation loop in its final iteration on this pair.
example : Oak.BoundedLawsExtracted.dnf_union_denotes 0 0 0 8 = none ∧
    Oak.BoundedLawsExtracted.dnf_union_denotes 0 0 0 9 = some true := by decide +kernel
example : Oak.BoundedLawsExtracted.decide_is_containment 0 0 16 = none ∧
    Oak.BoundedLawsExtracted.decide_is_containment 0 0 17 = some true := by decide +kernel
example : Oak.BoundedLawsExtracted.subtype_trans 1 1 1 0 = some true := by decide +kernel

run_cmd do
  for law in [
    ``clause_merge_denotes, ``dnf_union_denotes, ``dnf_product_denotes, ``decide_sound,
    ``decide_complete, ``dnf_covered_exact, ``dnf_countermodel_first, ``decide_is_containment,
    ``subtype_refl, ``subtype_trans, ``bottom_le, ``le_top,
    ``le_join_left, ``le_join_right, ``join_least, ``meet_le_left,
    ``meet_le_right, ``meet_greatest, ``join_comm, ``meet_comm,
    ``join_assoc, ``meet_assoc, ``join_idem, ``meet_idem,
    ``join_bottom, ``meet_top, ``join_top, ``meet_bottom,
    ``join_absorption, ``meet_absorption] do
    for axiomName in ← Lean.collectAxioms law do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{law} depends on nonstandard axiom {axiomName}"
