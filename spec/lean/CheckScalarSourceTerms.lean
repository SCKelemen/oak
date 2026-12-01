import Oak.ScalarSourceTerms
import Lean

open Oak.ScalarSourceTerms

run_cmd do
  for name in [``Word.source_eval, ``Word.term_width, ``Word.term_value, ``Test.term_value,
      ``Claim.read_sound, ``checked_source_outcome] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
