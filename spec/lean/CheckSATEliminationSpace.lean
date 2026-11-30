import Oak.SATEliminationSpace
import Lean

open Oak.SATPropagation Oak.SATPropagation.EliminationSpace

namespace EliminationSpaceChecks

-- A deleted parent between two live parents consumes no stack space.
private def layout : SatLayout := { (default : SatLayout) with
  occ_list_at := 0, lengths_at := 4, lock_at := 7, starts_at := 10, store_at := 13, elim_at := 18, state_at := 32, store_cap := 8 }
private def arena : Array UInt32 := #[0,1,2,0,2,42,2,0,2,0,0,0,2,1,3,1,5,0] ++ Array.replicate 64 0

example : (sat_positive_parents layout arena 0 3 4).map Prod.fst = some ⟨2,8⟩ := by decide +kernel
example : (sat_positive_parents layout arena 0 3 3).isNone := by decide +kernel

private def save (l : SatLayout) : Option (Bool × Bool × List UInt32 × UInt32) := do
  let (first,a) ← sat_push_eliminated l arena 0 1 3
  let (second,b) ← sat_push_eliminated l a 2 1 3
  pure (first,second,(List.range 8).map (fun i => b.getD (18+i) 0),used l b)

example : save layout = some (true,true,[1,3,1,2,1,5,1,2],8) := by decide +kernel
example : save { layout with store_cap := 7 } = some (true,false,[1,3,1,2,0,0,0,0],4) := by decide +kernel

-- A full UInt32 cursor and length still charge their true sum in UInt64.
example : sat_elim_parent_end 4294967295 4294967295 0 = some 8589934592 := by decide +kernel

run_cmd do
  for n in [``sparse_iff,``reservation,``reserved_prefix,``push_reserved,``push_declined] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end EliminationSpaceChecks
