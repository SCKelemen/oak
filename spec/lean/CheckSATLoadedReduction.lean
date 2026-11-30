import Oak.SATLoadedReduction
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.WatchReachability

namespace LoadedReductionChecks

set_option maxRecDepth 8192

private def l := (sat_layout 3 4 8 16 0).get!
private def dirty := Array.replicate l.total.toNat (77 : UInt32)
-- A unit, a ternary clause whose first watch it falsifies, and a binary.
private def input : Array UInt32 := #[LRAT_MAGIC,3,3,9,0,0,0,0,1,1,3,0,2,4,2,2,4]
private def m := ((sat_load_formula_pass l dirty input 84 true 128).getD (false,#[])).2
private theorem read : sat_load_formula_pass l dirty input 84 true 128 = some (true,m) := by decide +kernel
private def a := ((sat_propagate l m 16).getD (0,#[])).2
private theorem run : sat_propagate l m 16 = some (SAT_NONE,a) := by decide +kernel
private theorem budget : CNFEmission.sat_allocation_fits 3 4 8 16 0 = some true := by decide +kernel
private theorem made : sat_layout 3 4 8 16 0 = some l := by decide +kernel
private theorem size : l.total.toNat ≤ dirty.size := by simp [dirty]

-- The real suffix scan actually changes the ternary row's first literal.
-- All three spans remain ordered and the reduction handoff takes the result.
example : ActiveDB.start l a 0 = 0 ∧ ActiveDB.start l a 1 = 1 ∧ ActiveDB.start l a 2 = 4 ∧
    word l m 1 0 = 0 ∧ word l a 1 0 = 4 ∧ word l a 1 2 = 0 := by decide +kernel
example : ActiveDB.Ordered l a := by
  have accepted := loaded budget made size read
  exact accepted.ordered.headers (propagation_headers accepted.world run).1
example : ∃ marked recorded compacted remapped out, ReductionCalls l a marked recorded compacted remapped out 16 ∧
    out.size=a.size ∧ World l out :=
  reduce_after_loaded_propagation budget made size read run (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- This perturbation moves the first span to unused space after the other
-- two. It stays separate and in bounds, but cannot satisfy monotone order.
private def reversed := a.setIfInBounds l.starts_at.toNat 6
example : ActiveDB.start l reversed 1 + ActiveDB.width l reversed 1 ≤ ActiveDB.start l reversed 2 ∧
    ActiveDB.start l reversed 2 + ActiveDB.width l reversed 2 ≤ ActiveDB.start l reversed 0 ∧
    ActiveDB.start l reversed 0 + ActiveDB.width l reversed 0 ≤ l.store_cap.toNat ∧
    ¬ ActiveDB.Ordered l reversed := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro order
  exact (by decide +kernel : ¬ ActiveDB.start l reversed 0 + ActiveDB.width l reversed 0 ≤ ActiveDB.start l reversed 1)
    (order 0 1 (by decide) (by decide +kernel))

-- Empty descriptors may share their start. The nonempty row after both
-- starts there too. The packed frontier stays at zero until a word is added.
private def empties : Array UInt32 := #[LRAT_MAGIC,3,3,4,0,0,0,0,0,0,1,2]
private def emptyRows := ((sat_load_formula_pass l dirty empties 84 true 128).getD (false,#[])).2
example : ActiveDB.count l emptyRows = 3 ∧ ActiveDB.width l emptyRows 0 = 0 ∧ ActiveDB.width l emptyRows 1 = 0 ∧
    ActiveDB.width l emptyRows 2 = 1 ∧ ActiveDB.start l emptyRows 0 = 0 ∧ ActiveDB.start l emptyRows 1 = 0 ∧
    ActiveDB.start l emptyRows 2 = 0 := by decide +kernel
example : ActiveDB.Ordered l emptyRows :=
  (loaded budget made size (words:=empties) (budget:=84) (quiet:=true) (fuel:=128) (out:=emptyRows) (by decide +kernel)).ordered

run_cmd do
  for n in [``ActiveDB.Ordered.headers,``ActiveDB.Ordered.adjacent,``WatchLoad.Appended.ordered,
      ``WatchLoad.LoaderState.insert,``loaded,``propagation_headers,``reduce_after_loading,``reduce_after_loaded_propagation] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end LoadedReductionChecks
