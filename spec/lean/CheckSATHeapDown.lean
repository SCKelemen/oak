import Oak.SATHeapDown
import Lean

open Oak.SATHeapDown Oak.SATHeapDownExtracted

-- Six variables of equal activity. The extra cells distinguish an unexpected
-- store to the gap, the activity table or the word following the inverse map.
private def arena : Array UInt32 :=
  #[77, 7,7,7,7,7,7, 88, 5,4,2,1,0,3, 99, 5,4,3,6,2,1, 111]

-- Right child 2 wins the tie against 4. Its only child 3 then wins against 5.
-- The expected result includes the inverse entries and every untouched word.
example : sat_heap_down arena 8 15 1 6 0 3 =
    some ((), #[77, 7,7,7,7,7,7, 88, 2,4,3,1,0,5, 99, 5,4,1,3,2,6, 111]) := by
  decide +kernel

-- Giving variable 4 maximum activity reverses the initial choice.
example : sat_heap_down (arena.setIfInBounds 5 0xffffffff) 8 15 1 6 0 3 =
    some ((), #[77, 7,7,7,7,0xffffffff,7, 88, 4,0,2,1,5,3, 99, 2,4,3,6,1,5, 111]) := by
  decide +kernel

-- An already-winning root makes no stores, even when its inverse entry is stale.
private def winner := (arena.setIfInBounds 6 0xffffffff).setIfInBounds 20 47
example : sat_heap_down winner 8 15 1 6 0 2 = some ((),winner) ∧
    sat_heap_down winner 8 15 1 6 0 1 = none := by decide +kernel

example : sat_heap_down arena 8 15 1 6 0 2 = none ∧
    sat_heap_down arena 8 15 1 6 3 0 = some ((),arena) ∧
    sat_heap_down arena 8 15 1 0 0 0 = some ((),arena) := by decide +kernel

run_cmd do
  for name in [``Oak.SATHeapDown.fitsAllocated, ``Oak.SATHeapDown.refines, ``Oak.SATHeapDown.repairs, ``Oak.SATHeapDown.correct] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
