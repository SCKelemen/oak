import Oak.SATHeap
import Lean

open Oak.SATHeap

-- Equal activity moves variable 1 over 4 and 5. The inverse map also keeps
-- the position of variable 2, which is outside the sift path.
private def start : State :=
  ⟨fun i => [5, 4, 2, 1][i]?.getD 0, fun v => [0, 4, 3, 0, 2, 1][v]?.getD 0⟩
private def result := heldUp (satBefore (fun _ => 7)) 3 start
example : (List.range 4).map result.heap = [1, 5, 2, 4] ∧
    (List.range 6).map result.pos = [0, 1, 3, 0, 4, 2] := by decide +kernel

run_cmd do
  for name in [``sift_agrees, ``sat_sift_agrees, ``heldUp_positions, ``parent_word, ``position_word] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
