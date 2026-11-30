import Oak.SATRawModels
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.FormulaLoad

namespace RawLoaderChecks
set_option maxRecDepth 4096

private def layout := (sat_layout 2 5 8 0 0).get!
private def dirty := Array.replicate layout.total.toNat (37 : UInt32)
private def input (count : UInt32) (body : Array UInt32) :=
  #[LRAT_MAGIC,2,count,body.size.toUInt32,0,0,0,0] ++ body
private def load (words : Array UInt32) := sat_load_formula_pass layout dirty words 42 true 256
private def mem (words : Array UInt32) := (load words).get!.2

private theorem admit : CNFEmission.sat_allocation_fits 2 5 8 0 0=some true := by decide +kernel
private theorem made : sat_layout 2 5 8 0 0=some layout := by decide +kernel
private theorem room : layout.total.toNat ≤ dirty.size := by simp [dirty]
private theorem replay {r : Option (Bool × Array UInt32)} (ok : r.map Prod.fst=some true) :
    r=some (true,r.get!.2) := by
  cases r with
  | none => contradiction
  | some p => obtain ⟨b,m⟩ := p; cases ok; rfl

-- The tautology is skipped, the duplicate is removed, and an input unit
-- fixes the first variable. The original formula has just one 2-bit model.
private def good := input 3 #[2,0,1,3,0,0,2,1,1]
private def original : List (List UInt32) := [[0,1],[0,0,2],[1]]
private theorem goodLoad : load good=some (true,mem good) := replay (by decide +kernel)
private theorem goodDecode : SATModel.decodeFormula good=some original := by decide +kernel

example (a : RupCheck.Assignment) : ActiveDB.Completes layout (mem good) a ↔ a 0=true ∧ a 1=false := by
  obtain ⟨rows,found,models⟩ := raw_models admit made room (words:=good) (by decide +kernel) goodLoad
  rw [goodDecode] at found
  obtain rfl : original=rows := Option.some.inj found
  rw [models a,database_models]
  simp [original,SatisfiesWords,RupCheck.SatisfiesClause,RupCheck.Holds,SATModel.literal]
  cases a 0 <;> cases a 1 <;> decide

private def opposite := input 2 #[1,0,1,1]
private def emptyRow := input 1 #[0]
private def emptyInput := input 0 #[]
private def conflicting := input 4 #[2,0,1,3,0,0,2,1,1,1,3]
private def branch := sat_propagate layout (mem conflicting) 32

-- Contradictory initial units can leave a pending reason without an immediate
-- propagation conflict. An empty clause instead sets UNSAT before propagation.
example : (load opposite).map Prod.fst=some true ∧ Queue.word layout (mem opposite) ST_PENDING=1 ∧
    (load emptyRow).map Prod.fst=some true ∧ Queue.word layout (mem emptyRow) ST_STATUS=SAT_UNSATISFIABLE := by
  decide +kernel

example (a : RupCheck.Assignment) : ¬ ActiveDB.Completes layout (mem opposite) a := by
  obtain ⟨rows,found,models⟩ := raw_models admit made room (words:=opposite) (out:=mem opposite) (by decide +kernel)
    (replay (r:=load opposite) (by decide +kernel))
  have decoded : SATModel.decodeFormula opposite=some [[0],[1]] := by decide +kernel
  rw [decoded] at found
  obtain rfl := Option.some.inj found
  rw [models a,database_models]
  simp [SatisfiesWords,RupCheck.SatisfiesClause,RupCheck.Holds,SATModel.literal]
  cases a 0 <;> decide

example (a : RupCheck.Assignment) : ActiveDB.Completes layout (mem emptyInput) a := by
  obtain ⟨rows,found,models⟩ := raw_models admit made room (words:=emptyInput) (out:=mem emptyInput) (by decide +kernel)
    (replay (r:=load emptyInput) (by decide +kernel))
  have decoded : SATModel.decodeFormula emptyInput=some [] := by decide +kernel
  rw [decoded] at found
  obtain rfl := Option.some.inj found
  rw [models a,database_models]; simp

-- Changing the input by adding the opposite of the forced second variable
-- produces a real propagated conflict. Its refutation concerns the raw words.
example : ∃ rows, SATModel.decodeFormula conflicting=some rows ∧
    ¬∃ a, RupCheck.Models a (SATModel.database rows) := by
  have executed : branch=some (branch.get!.1,branch.get!.2) := by decide +kernel
  exact raw_conflict admit made room (words:=conflicting) (by decide +kernel)
    (replay (r:=load conflicting) (by decide +kernel)) executed (by decide +kernel)

example : (load (input 1 #[0,0])).map Prod.fst=some false ∧
    SATModel.decodeFormula (input 1 #[0,0])=none := by decide +kernel

run_cmd do
  for n in [``FormulaLoad.frame_completes,``FormulaLoad.unit_models,``FormulaLoad.classify_retained,
      ``FormulaLoad.consume_models,``FormulaLoad.raw_models,``FormulaLoad.raw_propagation,``FormulaLoad.raw_conflict] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end RawLoaderChecks
