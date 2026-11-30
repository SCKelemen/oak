import Oak.BDDUniqueInit
import Lean

open Oak.CNFEmission Oak.BDDUnique Oak.BDDUnique.Init

private def small := (layout_for 2 0 16).get!
private def marker : UInt32 := 0xfffffff1
private def dirty (l : Layout) := Array.replicate (l.total.toNat+1) marker

-- Start with a stale nonzero fingerprint at the masked index and a dirty count.
example : entry small (dirty small) small.umask=marker ∧ count small (dirty small)=marker ∧ fuel small=21 :=
  by decide +kernel

example : ∃ out, solver_init small (dirty small) 21 = some ((),out) ∧
    entry small out small.umask=0 ∧ out.getD (small.stack_at-1).toNat 0=0 ∧ count small out=1 := by
  obtain ⟨out,h,_,z,countOne,_⟩ := diagram (cap:=2) (terms:=0) (variants:=1) (allocFuel:=16) (l:=small)
    (steps:=21) (dirty small) (by decide +kernel) (by decide +kernel) (by simp [dirty]) (by decide +kernel)
  have last : entry small out small.umask=0 := z _ (by decide +kernel) (by decide +kernel)
  have cache : out.getD (small.stack_at-1).toNat 0=0 := z _ (by decide +kernel) (by decide +kernel)
  -- Read the concrete count from the public initialization postcondition.
  exact ⟨out,h,last,cache,countOne⟩

example : solver_init small (dirty small) 20 = none :=
  insufficient (cap:=2) (terms:=0) (variants:=1) (allocFuel:=16) _ (by decide +kernel)
    (by decide +kernel) (by simp [dirty]) (by decide +kernel)

example : clear_table_words #[marker,17,marker,3] 5 = some ((),#[0,0,0,0]) ∧
    clear_table_words #[marker,17,marker,3] 4=none := by decide +kernel

-- Zero cap is admitted. Slot zero aliases the terminal records and is
-- restored by the subsequent terminal zero stores.
private def zeroCap := (layout_for 0 0 16).get!
example : zeroCap.unique_at=zeroCap.var_at ∧ fuel zeroCap=17 := by decide +kernel
example : ∃ out, solver_init zeroCap (dirty zeroCap) 17=some ((),out) ∧ entry zeroCap out 0=0 := by
  obtain ⟨out,h,_,z,_⟩ := diagram (cap:=0) (terms:=0) (variants:=1) (allocFuel:=16) (l:=zeroCap)
    (steps:=17) (dirty zeroCap) (by decide +kernel) (by decide +kernel) (by simp [dirty]) (by decide +kernel)
  exact ⟨out,h,z _ (by decide +kernel) (by decide +kernel)⟩

run_cmd do
  for name in [``clear, ``diagram, ``insufficient, ``of_run, ``diagram_intern] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
