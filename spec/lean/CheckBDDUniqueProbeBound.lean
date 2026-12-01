import Oak.BDDUniqueProbeBound
import Lean

open Oak.CNFEmission
open Oak.BDDUnique.ARM64Probe (successor)

-- A one-slot production table wraps to its sole bucket. The eight-slot
-- table visits 6, 7, 0, 1, including the wrap used in the distance proof.
example : ((layout_for 0 0 10).map fun l => (l.umask, successor l 0)) = some (0,0) ∧
    ((layout_for 4 0 10).map fun l => (l.umask, successor l 6, successor l 7, successor l 0)) =
      some (7,7,0,1) := by decide +kernel

run_cmd do
  for name in [``Oak.BDDUnique.ProbeBound.vacancy, ``Oak.BDDUnique.ProbeBound.allocation_path] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
