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

-- Equal activities choose the smaller right child. The next iteration has
-- only a left child, so the held 9 moves down a second level. Slots off
-- that path and the absent variables' zero inverse positions stay exact.
private def downStart : State :=
  ⟨fun i => [9, 5, 2, 4, 3, 7, 91][i]?.getD 0,
   fun v => [0, 0, 3, 5, 4, 2, 0, 6, 0, 1][v]?.getD 0⟩
private def downResult := heldDown (satBefore (fun _ => 4)) 6 0 downStart

example : (List.range 7).map downResult.heap = [2, 5, 7, 4, 3, 9, 91] ∧
    (List.range 10).map downResult.pos = [0, 0, 1, 5, 4, 2, 0, 3, 0, 6] := by decide +kernel

-- Higher activity beats smaller ID; this time child 5 wins over child 2.
example : bestChild (satBefore (fun v => if v = 5 then 8 else 4)) 6 0 downStart = 1 := by
  decide +kernel

-- An empty heap, a leaf, and an already-winning root retain the entire state.
example (s : State) : heldDown (satBefore (fun _ => 4)) 0 0 s = s := by rfl
example (s : State) : heldDown (satBefore (fun _ => 4)) 6 3 s = s := by rfl
example : heldDown (satBefore (fun v => if v = 9 then 8 else 4)) 6 0 downStart = downStart := by
  rfl

run_cmd do
  for name in [``sift_agrees, ``sat_sift_agrees, ``heldUp_positions, ``parent_word, ``position_word,
      ``siftDown_agrees, ``sat_siftDown_agrees, ``swapDown_positions, ``heldDown_positions, ``children_word] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
