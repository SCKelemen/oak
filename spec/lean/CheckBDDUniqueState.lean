import Oak.BDDUnique
import Lean

open Oak.CNFEmission Oak.BDDUnique

private def l := (layout_for 4 0 16).get!
private theorem allocated : Geometry l :=
  geometry (cap:=4) (terms:=0) (variants:=1) (f:=16) (by decide +kernel) (by decide +kernel)

-- The high fingerprint in an occupied slot differs from the original node+1.
-- The two insertions use adjacent probe slots, preserving the original triple.
private def a1 := insertWords l (zeroTable l) 1 4 13 1 0 2
private def b1 := insertWords l (zeroTable l) 1 4 13 1 0 (packed l.umask (hashWord 13 1 0) 1)
private def a2 := insertWords l a1 2 5 6 3 2 3
private def b2 := insertWords l b1 2 5 6 3 2 (packed l.umask (hashWord 6 3 2) 2)

private theorem first : State l a1 b1 := by
  have ct : count l (zeroTable l) = 1 := by decide +kernel
  have step := (State.zeroTable allocated).insert (h:=4) (by decide +kernel) (by decide +kernel)
    (by rw [ct]; decide +kernel) 13 1 0
  dsimp only at step
  rw [ct] at step
  exact step
private theorem second : State l a2 b2 := by
  have ct : count l a1 = 2 := by decide +kernel
  have step := first.insert (h:=5) (by decide +kernel) (by decide +kernel)
    (by rw [ct]; decide +kernel) 6 3 2
  dsimp only at step
  rw [ct] at step
  exact step

example : (hashWord 13 1 0 &&& l.umask) = 4 ∧ (hashWord 6 3 2 &&& l.umask) = 4 ∧
    ((mk l (zeroTable l) 13 1 0 8).map Prod.fst) = some 2 ∧
    ((mk l b1 6 3 2 8).map (fun p => (p.1, entry l p.2 5))) = some (4,entry l b2 5) ∧
    ((mk l b2 13 1 0 8).map (fun p => (p.1,count l p.2))) = some (2,3) := by decide +kernel

example : entry l a2 4 = 2 ∧ entry l a2 5 = 3 ∧ entry l b2 4 ≠ 2 ∧
    entry l b2 4 &&& l.umask = 1 ∧ entry l b2 5 &&& l.umask = 2 ∧
    entry l b2 6 = 0 ∧ readCell l b2 (.var 1) = 13 ∧ readCell l b2 (.var 2) = 6 ∧
    count l a2 = 3 ∧ count l b2 = 3 := by decide +kernel
example : State l (store l a2 .exceeded 1) (store l b2 .exceeded 1) := second.exhaust

-- A high-bit change that still decodes to the correct ID violates the state relation.
example : ¬ State l a2 (store l b2 (.slot 4) (entry l b2 4 ^^^ 0x80000000)) := by
  intro s
  have wrong := (s.occupied (h:=4) (by decide +kernel) (by decide +kernel)).1
  exact (by decide +kernel : ¬ entry l (store l b2 (.slot 4) (entry l b2 4 ^^^ 0x80000000)) 4 =
      packed l.umask (nodeHash l a2 (entry l a2 4-1)) (entry l a2 4-1)) wrong

-- A collision at the occupied home slot needs another probe and a final
-- loop step. Both implementations report fuel exhaustion at the same point.
set_option maxRecDepth 16384 in
example : Reference.mk l a1 6 3 2 2 = none ∧ mk l b1 6 3 2 2 = none ∧
    Reference.mk l a1 6 3 2 3 = some (4,a2) ∧ mk l b1 6 3 2 3 = some (4,b2) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

run_cmd do
  for name in [``intern, ``geometry, ``State.initial, ``State.zeroTable, ``State.countEq, ``State.empty,
      ``State.occupied, ``State.insert, ``State.exhaust] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
