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

-- The same insertion follows a different parent in a four-child heap:
-- slot 3 attaches directly to the root, leaving slot 1 and its inverse untouched.
private def fourUp := heldUp (satBefore (fun _ => 7)) 3 start 4
example : (List.range 4).map fourUp.heap = [1, 4, 2, 5] ∧
    (List.range 6).map fourUp.pos = [0, 1, 3, 0, 2, 4] := by decide +kernel

-- Append 1 below 3 in the ordered prefix [2, 3, 4, 5, 6]. It wins both
-- comparisons on the path from slot 5 to the root.
private def appended : State :=
  ⟨fun i => [2, 3, 4, 5, 6, 1][i]?.getD 0, fun v => [0, 6, 1, 2, 3, 4, 5][v]?.getD 0⟩
private def inserted := heldUp (satBefore (fun _ => 7)) 5 appended 4
example : (List.range 6).map inserted.heap = [1, 2, 4, 5, 6, 3] ∧
    (List.range 7).map inserted.pos = [0, 1, 2, 6, 3, 4, 5] := by decide +kernel
example : HeapOrdered (fun _ => 7) 4 6 inserted := by
  apply heldUp_insert_ordered (fun _ => 7) 4 5 appended
  intro k positive live
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> unfold Dominates <;> decide +kernel

-- Equal activities choose the smaller right child. The next iteration has
-- only a left child, so the held 9 moves down a second level. Slots off
-- that path and the absent variables' zero inverse positions stay exact.
private def downStart : State :=
  ⟨fun i => [9, 5, 2, 6, 8, 7, 91][i]?.getD 0,
   fun v => [0, 0, 3, 0, 0, 2, 4, 6, 5, 1][v]?.getD 0⟩
private def downResult := heldDown (satBefore (fun _ => 4)) 6 0 downStart

example : (List.range 7).map downResult.heap = [2, 5, 7, 6, 8, 9, 91] ∧
    (List.range 10).map downResult.pos = [0, 0, 1, 0, 0, 2, 4, 3, 5, 6] := by decide +kernel

-- The initial root loses to child 2, all other edges are ordered, and
-- every live edge is ordered after the sift.
example : ¬ Dominates (fun _ => 4) (downStart.heap 0) (downStart.heap 2) ∧
    (∀ p c : Fin 6, p.val ≠ 0 → Child p.val c.val →
      Dominates (fun _ => 4) (downStart.heap p.val) (downStart.heap c.val)) ∧
    (∀ p c : Fin 6, Child p.val c.val →
      Dominates (fun _ => 4) (downResult.heap p.val) (downResult.heap c.val)) := by
  unfold Child Dominates
  decide +kernel

-- Higher activity beats smaller ID; this time child 5 wins over child 2.
example : bestChild (satBefore (fun v => if v = 5 then 8 else 4)) 6 0 downStart = 1 := by
  decide +kernel

-- An empty heap, a leaf, and an already-winning root retain the entire state.
example (s : State) : heldDown (satBefore (fun _ => 4)) 0 0 s = s := by rfl
example (s : State) : heldDown (satBefore (fun _ => 4)) 6 3 s = s := by rfl
example : heldDown (satBefore (fun v => if v = 9 then 8 else 4)) 6 0 downStart = downStart := by
  rfl

-- The low lane fills the entire gap between consecutive activity values.
example : packedRank 0 0xffffffff = 0 ∧ packedRank 0xffffffff 0 = 0xffffffffffffffff ∧
    packedRank 1 0xffffffff > packedRank 0 0 := by decide +kernel

example : packedRank 7 0xfffffffe > packedRank 7 0xffffffff ∧
    ¬ packedRank 7 0 > packedRank 7 0 := by decide +kernel

run_cmd do
  for name in [``sift_agrees, ``sat_sift_agrees, ``heldUp_insert_ordered, ``heldUp_positions, ``parent_word, ``position_word,
      ``siftDown_agrees, ``sat_siftDown_agrees, ``swapDown_positions, ``heldDown_positions, ``children_word,
      ``packedRank_gt_iff, ``packedRank_satBefore, ``swapDown_repairs, ``heldDown_repairs,
      ``swapDown_frame, ``heldDown_frame, ``HeapOrdered.root_dominates, ``root_eq_of_same_members] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
