import Oak.SATInsertAssignments
import Oak.SATLoadedPropagation
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.WatchLoad Oak.SATPropagation.WatchVisit.Semantics

namespace InsertSemanticsChecks

set_option maxRecDepth 8192

private def l := (sat_layout 3 3 8 0 0).get!
private def dirty := Array.replicate l.total.toNat (77 : UInt32)
-- Load unit word 0; the old database and trail both require variable 0 false.
private def words : Array UInt32 := #[LRAT_MAGIC,3,1,2,0,0,0,0,1,0]
private def loaded := ((sat_load_formula_pass l dirty words 8 true 96).getD (false,#[])).2
private theorem original : LoaderState l loaded :=
  WatchReachability.loaded (vars:=3) (clauses:=3) (store:=8) (record:=0) (allocationFuel:=0)
    (initial:=dirty) (words:=words) (budget:=8) (quiet:=true) (fuel:=96) (by decide +kernel) (by decide +kernel)
    (by simp [dirty]) (by decide +kernel)

private theorem workCell {a} (s : LoaderState l a) (r : Region) (aux : r=.scratch ∨ r=.seen)
    (i : Nat) (hi : i<cap l r) (x : UInt32) : LoaderState l (put l a r i x) := by
  apply s.frame (by simp [put])
  intro k j keep bound
  have ne : k ≠ r := by rcases aux with rfl | rfl; exact keep.1; exact keep.2.1
  rw [write_read s.layout rfl r k hi bound x,if_neg (fun eq => ne eq.1)]

-- Preserve a deliberately nonzero seen word and both zero neighbours.
-- The first two scratch entries form the non-unit clause [4,2].
private def m := put l (put l (put l loaded .seen 1 9) .scratch 0 4) .scratch 1 2
private theorem state : LoaderState l m :=
  workCell (workCell (workCell original .seen (.inr rfl) 1 (by decide) 9) .scratch (.inl rfl) 0 (by decide) 4)
    .scratch (.inl rfl) 1 (by decide) 2

private def inserted (n : UInt32) := ((sat_add_learnt l m n 17 4).getD (SAT_NONE,#[])).2
private theorem sizes {n : UInt32} (small : n.toNat≤2) : n.toNat≤l.vars.toNat := by
  change n.toNat≤3; omega
private theorem bounded {n : UInt32} (small : n.toNat≤2) (i : Nat) (h : i<n.toNat) :
    SATEnqueue.varIndex (get l m .scratch i)<l.vars.toNat := by
  have two : ∀ j : Fin 2, SATEnqueue.varIndex (get l m .scratch j.val)<l.vars.toNat := by decide +kernel
  exact two ⟨i,by omega⟩

private theorem replay (n : UInt32) (small : n.toNat≤2) : sat_add_learnt l m n 17 4=some (1,inserted n) := by
  have cases : n.toNat=0 ∨ n.toNat=1 ∨ n.toNat=2 := by omega
  have levels : n=0 ∨ n=1 ∨ n=2 := cases.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp)
  rcases levels with rfl | rfl | rfl <;> decide +kernel
private theorem checked (n : UInt32) (small : n.toNat≤2) : Inserted l m (inserted n) n 1 :=
  state.insert_semantics (sizes small) (bounded small) (replay n small) (by decide)

example : clauseAt l (inserted 1) 1=[SATModel.literal (get l (inserted 1) .scratch 0)] :=
  (checked 1 (by decide)).unitClause rfl

-- Wide insertion copies both words and links both new nodes. It changes
-- neither the old unit clause nor the assignments or scratch marks.
example : clauseAt l (inserted 2) 0 = [SATModel.literal 0] ∧ clauseAt l (inserted 2) 1 =
    [SATModel.literal 4,SATModel.literal 2] ∧ get l (inserted 2) .heads 4 = 2 ∧ get l (inserted 2) .heads 2 = 3 ∧
    (List.range 3).map (get l (inserted 2) .seen) = [0,9,0] ∧
    (List.range 3).map (get l (inserted 2) .assign) = [1,0,0] := by decide +kernel

private def accepts : RupCheck.Assignment := fun _ => false
private def rejects : RupCheck.Assignment := fun i => i != 0
private theorem prior (p : RupCheck.Assignment) (p0 : p 0=false) : ActiveDB.Completes l m p := by
  constructor
  · intro v hv
    have inside : v<3 := hv
    have cases : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases cases with rfl | rfl | rfl
    · refine ⟨fun _ => p0,fun impossible => False.elim ?_⟩
      exact (by decide +kernel : value l m 0 ≠ 2) impossible
    all_goals constructor <;> intro impossible <;> first
      | exact ((by decide +kernel : value l m 1 ≠ 1) impossible).elim
      | exact ((by decide +kernel : value l m 1 ≠ 2) impossible).elim
      | exact ((by decide +kernel : value l m 2 ≠ 1) impossible).elim
      | exact ((by decide +kernel : value l m 2 ≠ 2) impossible).elim
  · intro c hc
    have one : ActiveDB.count l m=1 := by decide +kernel
    rw [one] at hc
    have isZero : c=0 := UInt32.toNat_inj.mp (show c.toNat=0 by omega)
    subst c
    exact ⟨SATModel.literal 0,by decide +kernel,p0⟩

-- Only the extension making a new literal true survives. If the inserted
-- row is empty, even the previously completing extension ceases to complete.
example : ActiveDB.Completes l (inserted 2) accepts := by
  apply ((checked 2 (by decide)).completes accepts).mpr
  exact ⟨prior _ rfl,SATModel.literal 4,by decide +kernel,rfl⟩
example : ActiveDB.Completes l m rejects ∧ ¬ ActiveDB.Completes l (inserted 2) rejects := by
  refine ⟨prior _ rfl,?_⟩
  intro comp
  obtain ⟨_,lit,hm,yes⟩ := ((checked 2 (by decide)).completes rejects).mp comp
  have two : scratchClause l m 2 = [SATModel.literal 4,SATModel.literal 2] := by decide +kernel
  simp only [two,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  all_goals exact Bool.noConfusion (show true = false from yes)
example : ¬ ∃ a, ActiveDB.Completes l (inserted 0) a := by
  rintro ⟨a,comp⟩
  obtain ⟨_,lit,member,_⟩ := ((checked 0 (by decide)).completes a).mp comp
  exact List.not_mem_nil member

-- A valuation that only changes the first variable outside this layout
-- produces the identical acceptance result.
private def outside : RupCheck.Assignment := fun v => v == 3
example : ActiveDB.Completes l (inserted 2) outside ↔ ActiveDB.Completes l m accepts ∧
    RupCheck.SatisfiesClause accepts (scratchClause l m 2) := by
  apply state.insert_completes_on_variables (sizes (by decide)) (bounded (by decide)) (replay 2 (by decide)) (by decide)
  intro v hv
  change v<3 at hv
  simp only [outside,accepts,beq_eq_false_iff_ne]; omega

run_cmd do
  for n in [``LoaderState.insert_semantics,``Inserted.models,``Inserted.completes,``Inserted.unitClause,
      ``Inserted.unit_holds,``completes_on_variables,``LoaderState.insert_completes_on_variables] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end InsertSemanticsChecks
