import Oak.SATEliminationGroupFrame
import Lean

namespace EliminationGroupChecks

open Oak.SATPropagation EliminationSpace EliminationPush EliminationGroup

private def l := (sat_layout 3 3 18 0 0).get!
-- Two live parents, one repeated occurrence, one previously deleted row,
-- and a three-word prefix left by an earlier pivot.
private def arena (start : UInt32) : Array UInt32 := Id.run do
  let mut a := Array.replicate l.total.toNat 71
  for (i,v) in [(0,0),(1,2),(2,5)] do a := a.setIfInBounds (l.starts_at.toNat+i) v
  for (i,v) in [(0,2),(1,3),(2,1)] do a := a.setIfInBounds (l.lengths_at.toNat+i) v
  for (i,v) in [(0,1),(1,5),(2,3),(3,1),(4,5),(5,1)] do a := a.setIfInBounds (l.store_at.toNat+i) v
  for (i,v) in [(0,1),(1,0),(2,2)] do a := a.setIfInBounds (l.lock_at.toNat+i) v
  for (i,v) in [(0,1),(1,0),(2,1),(3,2)] do a := a.setIfInBounds (l.occ_list_at.toNat+i) v
  for (i,v) in [(0,88),(1,89),(2,90)] do a := a.setIfInBounds (l.elim_at.toNat+i) v
  return a.setIfInBounds (cursorAt l) start

private def a := arena 3
private def result := (sat_save_positive_parents l a 1 0 4 true 32).get!.2

private theorem geo : Geometry l a.size :=
  EliminationGroup.allocated (v:=3) (c:=3) (s:=18) (r:=0) (f:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem slots : Interval l a 0 4 3 := by
  refine ⟨by decide +kernel,?_⟩
  intro q lo hi
  have small : q.toNat<4 := hi
  have cases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by
    have h : q.toNat=0 ∨ q.toNat=1 ∨ q.toNat=2 ∨ q.toNat=3 := by omega
    exact h.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp))
  rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

example : ∃ out, sat_save_positive_parents l a 1 0 4 true 32=some (true,out) ∧
    stackWords l out=stackWords l a ++ (firstOnly (candidates l a 0 4)).flatMap (Row.encode 1) := by
  obtain ⟨out,run,h⟩ := save_reserved (pivot:=1) (first:=0) (limit:=4) (scanFuel:=16) (fuel:=32)
    (plan:=⟨3,17⟩) geo (by decide) (by decide) (by decide) slots (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨out,run,h.stack geo⟩

-- The preflight charges 17 including the duplicate, while the producer
-- ends at 12. Both payloads, footers, ordering and the original prefix
-- are visible in the physical result.
example : stackWords l result = [88,89,90,3,1,5,1,3,1,5,1,2] ∧ used l result=12 ∧
    (List.range 3).map (fun d => lockAt l result d.toUInt32)=[2,2,2] := by decide +kernel

-- A distinct prefix uses every reserved word.
example : ((sat_positive_parents l a 0 2 16).map (fun p => p.1.end_))=some 12 ∧
    (sat_save_positive_parents l a 1 0 2 true 32).map (fun p => used l p.2)=some 12 := by decide +kernel

-- Calling the loop after a rejected reservation exhibits a genuine partial
-- result. The first row fits; the second keeps its lock on failure.
private def tight := arena 10
example : ((sat_positive_parents l tight 0 4 16).map (fun p => p.1.end_)) = some 24 ∧
    (sat_save_positive_parents l tight 1 0 4 true 32).map (fun p => (p.1,used l p.2,lockAt l p.2 1,lockAt l p.2 0))
      = some (false,15,2,1) := by decide +kernel
example : sat_save_positive_parents l a 1 0 4 false 1=some (false,a) ∧
    sat_save_positive_parents l a 1 4 4 true 1=some (true,a) ∧
    sat_save_positive_parents l a 1 0 4 true 1=none := by decide +kernel

run_cmd do
  for n in [``EliminationGroup.allocated,``save_reserved,``Recorded.cursor,``Recorded.stack,``Recorded.lock,``Recorded.frame,
      ``exact_reserved_cursor] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end EliminationGroupChecks
