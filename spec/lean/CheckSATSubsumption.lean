import Oak.SATSubsumption
import Lean

open Oak.SATPropagation Oak.SATPropagation.Subsumption

-- At the penultimate word, one final match can still permit strengthening.
example : sat_subsumption_shortfall 2 4 2 4 0 = some false := by decide +kernel
-- One additional miss rules out both actions; the remaining word may match.
example : sat_subsumption_shortfall 1 4 2 4 0 = some true := by decide +kernel
example : ∀ extra, extra ≤ 1 → (1 : UInt32) + extra.toUInt32 ≠ 4 ∧
    (1 : UInt32) + extra.toUInt32 + 1 ≠ 4 := by
  intro extra h
  exact no_action (width := 4) (index := 2) (fuel := 0) (by decide) (by decide) (by decide) h

-- The upper bound still fits at the largest possible candidate width.
example : sat_subsumption_shortfall 4294967294 4294967295 4294967294 4294967295 0 = some false := by
  decide +kernel
example : sat_subsumption_shortfall 4294967293 4294967295 4294967294 4294967295 0 = some true := by
  decide +kernel

run_cmd do
  for n in [``shortfall_iff, ``no_action] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"
