import Oak.SATHeapRebuild
import Lean

open Oak Oak.SATHeap Oak.SATHeapDown Oak.SATHeapRebuildExtracted

namespace RebuildChecks

private def layout : Spans := ⟨8,16,0,7,7⟩
private def before : Array UInt32 :=
  ((#[0,65536,196608,131072,65536,1073741824,0xffffffff,77,
      0,1,2,3,4,5,6,88, 1,2,3,4,5,6,7,99] ++ Array.replicate 40 (0 : UInt32)).setIfInBounds 33 1).setIfInBounds 58 7
private def scaled : Array UInt32 :=
  ((#[0,1,3,2,1,16384,65535,77,
      0,1,2,3,4,5,6,88, 1,2,3,4,5,6,7,99] ++ Array.replicate 40 (0 : UInt32)).setIfInBounds 33 1).setIfInBounds 58 7
private def after : Array UInt32 :=
  ((#[0,1,3,2,1,16384,65535,77,
      6,5,2,3,4,0,1,88, 6,7,3,4,5,2,1,99] ++ Array.replicate 40 (0 : UInt32)).setIfInBounds 33 1).setIfInBounds 58 7

-- The highest activity begins below the second parent. Rescale, repair that
-- parent, then repair the root. All inverse entries and sentinel gap words
-- agree with the expected physical output.
example : sat_bump before 0 8 16 24 7 5 23 = some ((),after) ∧
    sat_bump.loop2 scaled 0 8 16 24 2 23 = some (after,0) := by decide +kernel

-- Omitting parent 1 leaves the high-priority grandchild below a weaker parent.
private def skipped := (((scaled.setIfInBounds 8 2).setIfInBounds 10 0).setIfInBounds 16 3).setIfInBounds 18 1
example : sat_bump.loop2 scaled 0 8 16 24 1 23 = some (skipped,0) ∧
    ¬ HeapOrdered (scores layout skipped) 4 7 (view layout skipped) := by
  refine ⟨by decide +kernel,?_⟩
  intro order
  have bad := order 6 (by decide) (by decide)
  exact (by unfold Dominates satBefore; decide +kernel : ¬ Dominates (scores layout skipped) ((view layout skipped).heap ((6-1)/4)) ((view layout skipped).heap 6)) bad

example : sat_bump.loop2 #[] 0 0 0 0 0 1 = some (#[],0) ∧
    sat_bump.loop2 scaled 0 8 16 24 2 1 = none := by decide +kernel

-- This input heap is already ordered. After right shifting, variables 0 and
-- 1 tie: the smaller ID must move to the root even though neither was bumped.
private def tieLayout : Spans := ⟨8,16,0,2,3⟩
private def tieBefore : Array UInt32 :=
  ((#[65536,65537,1073741824,0,0,0,0,77, 1,0,0,0,0,0,0,88, 2,1,0] ++
    Array.replicate 41 (0 : UInt32)).setIfInBounds 33 1).setIfInBounds 58 2
private def tieScaled := ((tieBefore.setIfInBounds 0 1).setIfInBounds 1 1).setIfInBounds 2 16384
private def tieAfter := (((tieScaled.setIfInBounds 8 0).setIfInBounds 9 1).setIfInBounds 16 1).setIfInBounds 17 2

example : HeapOrdered (scores tieLayout tieBefore) 4 2 (view tieLayout tieBefore) ∧
    ¬ HeapOrdered (scores tieLayout tieScaled) 4 2 (view tieLayout tieScaled) ∧
    sat_bump tieBefore 0 8 16 24 3 2 22 = some ((),tieAfter) := by
  refine ⟨?_,?_,by decide +kernel⟩
  · intro k lo hi
    have one : k=1 := by omega
    subst k; unfold Dominates satBefore; decide +kernel
  · intro order
    have bad := order 1 (by decide) (by decide)
    exact (by unfold Dominates satBefore; decide +kernel : ¬ Dominates (scores tieLayout tieScaled)
      ((view tieLayout tieScaled).heap 0) ((view tieLayout tieScaled).heap 1)) bad

end RebuildChecks

run_cmd do
  for name in [``SATHeapRebuild.allocated,``SATHeapRebuild.repair_next,``SATHeapRebuild.descend,
      ``SATHeapRebuild.rebuild,``SATHeapRebuild.Result.heapOrdered,``SATHeapRebuild.rescale] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
