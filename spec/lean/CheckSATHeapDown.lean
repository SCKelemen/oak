import Oak.SATHeapDown
import Lean

open Oak.SATHeapDown Oak.SATHeapDownExtracted

-- Six variables of equal activity. The extra cells distinguish an unexpected
-- store to the gap, the activity table or the word following the inverse map.
private def arena : Array UInt32 :=
  #[77, 7,7,7,7,7,7, 88, 5,4,2,1,0,3, 99, 5,4,3,6,2,1, 111]

-- The fourth child, variable 0, wins the four-way tie and is a leaf.
-- The expected result includes the inverse entries and every untouched word.
example : sat_heap_down arena 8 15 1 6 0 5 =
    some ((), #[77, 7,7,7,7,7,7, 88, 0,4,2,1,5,3, 99, 1,4,3,6,2,5, 111]) := by
  decide +kernel

-- Giving variable 4 maximum activity selects the first child. At that node
-- only one child exists, and it too outranks the held variable 5.
example : sat_heap_down (arena.setIfInBounds 5 0xffffffff) 8 15 1 6 0 5 =
    some ((), #[77, 7,7,7,7,0xffffffff,7, 88, 4,3,2,1,0,5, 99, 5,4,3,2,1,6, 111]) := by
  decide +kernel

-- An already-winning root makes no stores, even when its inverse entry is stale.
private def winner := (arena.setIfInBounds 6 0xffffffff).setIfInBounds 20 47
example : sat_heap_down winner 8 15 1 6 0 5 = some ((),winner) ∧
    sat_heap_down winner 8 15 1 6 0 4 = none := by decide +kernel

example : sat_heap_down arena 8 15 1 6 0 2 = none ∧
    sat_heap_down arena 8 15 1 6 3 0 = some ((),arena) ∧
    sat_heap_down arena 8 15 1 0 0 0 = some ((),arena) := by decide +kernel

-- The production allocator bounds the heap. At an unrestricted word maximum,
-- adding two in the branch guard would wrap and lose all internal nodes.
example : (((0xffffffff : UInt32)+2)/4).toNat = 0 ∧ Oak.SATHeap.Four.limit 0xffffffff = 1073741824 := by
  decide +kernel

run_cmd do
  for name in [``Oak.SATHeap.Four.best_dominates, ``Oak.SATHeap.Four.first_word,
      ``Oak.SATHeap.Four.swapDown_positions, ``Oak.SATHeap.Four.swapDown_repairs,
      ``Oak.SATHeapDown.fitsAllocated, ``Oak.SATHeapDown.refines, ``Oak.SATHeapDown.repairs, ``Oak.SATHeapDown.correct] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
