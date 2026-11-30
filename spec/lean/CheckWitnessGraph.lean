import Oak.WitnessGraph
import Lean

open Oak.WitnessGraph

-- References are renumbered; identical-looking immediate words stay data.
example (f : Nat → Nat) : (Row.rename
    ⟨4, 0, 64, .inr 9, .inl 9, .inr 2, 0xabcdef01, 0xffffffff⟩ f) =
    ⟨4, 0, 64, .inr (f 9), .inl 9, .inr (f 2), 0xabcdef01, 0xffffffff⟩ := rfl

run_cmd do
  for name in [``value_preserved, ``roots_preserved] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
