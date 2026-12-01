import Oak.BoundedFormulaLaws
import Lean

open Oak.BoundedLawsExtracted

-- The two atoms are nodes zero and one. Node two intersects them and
-- the root references that result twice. The other root is atom zero.
private def intersection : Formula := ⟨#[2,2,4,4],#[0,1,4,10]⟩
private def first : Formula := ⟨#[0,0,0,2],#[0,0,0,0]⟩

example : dnf_of intersection 9=some 8 ∧ dnf_of first 9=some 2 ∧
    is_subtype intersection first 9=some true ∧ is_subtype first intersection 9=some false ∧
    dnf_countermodel 2 8 9=some 1 ∧ denote first 1 9=some true ∧ denote intersection 1 9=some false := by
  decide +kernel

-- Eight iterations require one further call to observe termination. At
-- the threshold all three genuine source claims return true; one less
-- cannot normalize this concrete formula.
example : dnf_of_denotes intersection 1 8=none ∧ is_subtype_sound intersection first 1 8=none ∧
    is_subtype_complete first intersection 8=none ∧ dnf_of_denotes intersection 1 9=some true ∧
    is_subtype_sound intersection first 1 9=some true ∧ is_subtype_complete first intersection 9=some true := by
  decide +kernel

-- A reference to the current or a later node denotes bottom, including in
-- arrays of exactly the four words accepted at the Oak source boundary.
example : denote ⟨#[1,0,0,4],#[0,0,0,3]⟩ 255 9=some false ∧
    dnf_of ⟨#[1,0,0,4],#[0,0,0,3]⟩ 9=some 0 := by decide +kernel


run_cmd do
  for name in [``Oak.BoundedFormulaLaws.dnf_of_denotes, ``Oak.BoundedFormulaLaws.is_subtype_sound,
      ``Oak.BoundedFormulaLaws.is_subtype_complete] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
