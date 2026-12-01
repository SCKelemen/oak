import Oak.BDDBinaryFrames
import Lean

open Oak.CNFEmission Oak.BDDBinaryFrames

private def dirty : Array UInt32 := Array.range 22 |>.map Nat.toUInt32

-- The final child header touches the last arena word. The high operands
-- come from the parent and the intervening dirty words all survive.
example : start_high_child dirty 2 31 50 0 =
    some ((),#[0,1,2,3,4,2,6,7,8,50,10,11,12,13,14,15,16,17,31,7,8,0]) := by decide +kernel

-- One allocated frame cannot hold a child. A modularly wrapped subscript
-- can index an unrelated word, so the no-wrap fact is needed as well.
example : ((layout_for 1 0 16).get!).stack_cap = 1 ∧
    ((layout_for 2 0 16).get!).stack_cap = 2 ∧ ((0xffffffff : UInt32) + 1).toNat = 0 := by decide +kernel

run_cmd do
  for n in [``high, ``allocated_range, ``high_allocated] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"
