import Oak.SATBacktrackLayout
import Lean

open Oak.SATPropagation Oak.SATPropagation.Backtrack

private def small := (sat_layout 5 2 7 10 0).getD default
private def smallArena := Array.replicate 239 (0 : UInt32)

example : small.total = 239 ∧ small.state_at = 199 := by decide +kernel
example : Layout small ∧ heapCountAt small < smallArena.size :=
  allocated smallArena (vars := 5) (clauses := 2) (store := 7) (record := 10) (fuel := 0)
    (by decide +kernel) rfl (by decide +kernel)
example : Layout small ∧ heapCountAt small < smallArena.size :=
  allocated_footprint smallArena (vars := 5) (clauses := 2) (store := 7) (record := 10) (fuel := 0)
    (by decide +kernel) rfl (by decide +kernel)

-- Empty variable, clause, store and record tables are legal allocations.
private def emptyLayout := (sat_layout 0 0 0 0 0).getD default
example : emptyLayout.total = 73 ∧ emptyLayout.state_at = 33 := by decide +kernel
example : Layout emptyLayout ∧ heapCountAt emptyLayout < (Array.replicate 73 (0 : UInt32)).size :=
  allocated (Array.replicate 73 0) (vars := 0) (clauses := 0) (store := 0) (record := 0) (fuel := 0)
    (by decide +kernel) rfl (by decide +kernel)

-- Check both sides of the maximum admitted allocation without allocating it.
example : Oak.CNFEmission.sat_allocation_fits 0 0 0 1073741750 0 = some true ∧
    (sat_layout 0 0 0 1073741750 0).map SatLayout.total = some 1073741823 := by decide +kernel
example : Oak.CNFEmission.sat_allocation_fits 0 0 0 1073741751 0 = some false := by decide +kernel

run_cmd do
  for name in [``same_total, ``allocated, ``allocated_footprint] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
