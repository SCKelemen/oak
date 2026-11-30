import Oak.SATLoadSeed
import Oak.SATSignedElimination
import Lean

namespace Oak.SATPropagation.SignedLookup.Checks

private def l := (sat_layout 3 3 8 10 0).get!
private def cells := Array.replicate l.total.toNat (77 : UInt32)
private def frame : Array UInt32 := #[LRAT_MAGIC,3,1,2,0,0,0,0,1,2]
private def seed := (LoadInitialization.prepare l cells frame 84 false 256).get!
private def cached (m : Array UInt32) := [0,1,2,3,4,5].map (read l m)

-- Reused storage, a unit for x1, and a later eliminated variable x2.
example : cached cells = [77,77,77,77,77,77] ∧ cached seed = [0,0,0,0,0,0] := by decide +kernel
private def loaded := (sat_load_formula_pass l cells frame 84 false 256).get!
example : loaded.1 ∧ cached loaded.2 = [0,0,1,2,0,0] := by decide +kernel
private def afterMark := (sat_elimination_mark l loaded.2 2 0).get!.2
example : cached afterMark = [0,0,1,2,2,2] ∧ afterMark.getD (l.assign_at.toNat+2) 0 = SAT_ELIMINATED ∧
    afterMark.getD (l.state_at.toNat+24) 0 = 1 := by decide +kernel

-- Reconstruction writes the returned Boolean model when no more search occurs.
-- Its output can differ from the signed lookup; the preservation theorem ends at search.
example : ((sat_extend l afterMark 64).get!.2).getD (l.assign_at.toNat+2) 0 = 1 ∧
    read l ((sat_extend l afterMark 64).get!.2) 4 = 2 := by decide +kernel

open Lean in
run_cmd do
  for n in [``SignedLookup.allocated, ``SignedLookup.Regions.probeAddress, ``SignedLookup.Regions.probeDistinct, ``LoadInitialization.prepare_seed, ``LoadInitialization.accepted,
      ``WatchLoad.signed_frame, ``SignedLookup.mark_reads, ``SignedLookup.elimination] do
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} depends on {a}"

end Oak.SATPropagation.SignedLookup.Checks
