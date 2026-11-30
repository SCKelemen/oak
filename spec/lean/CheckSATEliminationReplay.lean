import Oak.SATEliminationReplay
import Lean

namespace EliminationReplayChecks
open Oak.RupCheck Oak.SolverLaws Oak.SolverLaws.Elimination

private def lit (v : Nat) (p : Bool) : Literal := ⟨v,p⟩
private def allFalse : Assignment := fun _ => false
private def allTrue : Assignment := fun _ => true

private theorem sat_cons (a : Assignment) (h : Literal) (t : Clause) :
    SatisfiesClause a (h :: t) ↔ Holds a h ∨ SatisfiesClause a t := by
  simp [SatisfiesClause,List.mem_cons,or_and_right,exists_or]

private theorem sat_nil (a : Assignment) : ¬ SatisfiesClause a [] := by simp [SatisfiesClause]

private def earlier : Group := ⟨0,[[lit 0 true, lit 1 false]],[[lit 0 false,lit 1 true]]⟩
private def later : Group := ⟨1,[[lit 1 true]],[[lit 1 false,lit 0 false]]⟩

-- Later variable 1 is restored first. That falsifies its negative literal
-- in the earlier positive parent, so both pivots finish true.
example : let groups := [earlier,later]
    reconstruct allFalse (groups.flatMap fullEntries).reverse =
      reconstruct allFalse (groups.flatMap positiveEntries).reverse ∧
    reconstruct allFalse (groups.flatMap positiveEntries).reverse 0 = true ∧
    reconstruct allFalse (groups.flatMap positiveEntries).reverse 1 = true ∧
    reconstruct allFalse (groups.flatMap positiveEntries).reverse 2 = false := by
  dsimp only
  constructor
  · apply reconstruct_positive_stack
    · decide +kernel
    · intro g _; rfl
  · simp [earlier,later,positiveEntries,tagged,reconstruct,allFalse,sat_cons,sat_nil,Holds,Oak.SolverLaws.flip,lit]

private def onlyNegative : Group := ⟨0,[],[[lit 0 false]]⟩
private def onlyPositive : Group := ⟨0,[[lit 0 true]],[]⟩

-- A true initial pivot violates the default hypothesis.
example : reconstruct allTrue (fullEntries onlyNegative).reverse 0 = false ∧
    reconstruct allTrue (positiveEntries onlyNegative).reverse 0 = true := by
  simp [onlyNegative,fullEntries,positiveEntries,tagged,reconstruct,allTrue,sat_cons,sat_nil,Holds,Oak.SolverLaws.flip,lit]

-- Repeating a pivot would let the newer group change the value on which
-- the older group relies. The two traces differ on this concrete variable.
example : let repeated := [onlyNegative,onlyPositive]
    reconstruct allFalse (repeated.flatMap fullEntries).reverse 0 = false ∧
    reconstruct allFalse (repeated.flatMap positiveEntries).reverse 0 = true := by
  simp [onlyNegative,onlyPositive,fullEntries,positiveEntries,tagged,reconstruct,
    allFalse,sat_cons,sat_nil,Holds,Oak.SolverLaws.flip,lit]

run_cmd do
  for n in [``reconstruct_positive_group,``reconstruct_positive_stack,``positive_group_models] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end EliminationReplayChecks
