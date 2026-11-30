import Oak.BoundedLatticeExtracted
import Std.Tactic.BVDecide

/-! The three-atom executable lattice uses one bit per clause. Each source
loop visits eight clauses and tests the exit condition once, so nine fuel is
sufficient. Extra fuel is arbitrary. -/

namespace Oak.BoundedLattice
open BoundedLatticeExtracted

private theorem merge_some (condition : Prop) [Decidable condition] (x y : α) :
    (if condition then some x else some y) = some (if condition then x else y) := by
  split <;> rfl

/-- Each bit of the upward closure agrees with the original subset search. -/
theorem coverage (d c : UInt8) (fuel : Nat) :
    (do let mask ← dnf_covered d fuel
        dnf_has mask (c &&& 7).toUInt32 fuel) = clause_covered d c (fuel + 9) := by
  simp [dnf_covered, dnf_has, clause_covered, clause_covered.loop1, clause_implies,
    bind, pure, Option.bind, merge_some]
  bv_decide

/-- An accepted pair covers each left clause by a subset from the right DNF. -/
theorem accepted_covers (left right c : UInt8) (fuel : Nat) :
    (do let accepted ← dnf_decide left right fuel
        let present ← dnf_has left (c &&& 7).toUInt32 fuel
        let covered ← clause_covered right c (fuel + 9)
        pure (!accepted || !present || covered)) = some true := by
  simp [dnf_decide, dnf_covered, dnf_has, clause_covered, clause_covered.loop1,
    clause_implies, bind, pure, Option.bind, merge_some]
  bv_decide

/-- Any earlier left clause is covered. The minimum is taken in clause-mask order. -/
theorem first_countermodel (left right c : UInt8) (fuel : Nat) :
    (do let first ← dnf_countermodel left right (fuel + 9)
        let present ← dnf_has left (c &&& 7).toUInt32 fuel
        let covered ← clause_covered right c (fuel + 9)
        pure (decide (first ≤ c) || !present || covered)) = some true := by
  simp [dnf_countermodel, dnf_countermodel.loop1, dnf_covered, dnf_has,
    clause_covered, clause_covered.loop1, clause_implies, bind, pure,
    Option.bind, merge_some]
  bv_decide

/-- For a rejected pair the first countermodel is a left clause uncovered by the right.
Accepted pairs return zero. -/
theorem decision_and_witness (left right : UInt8) (fuel : Nat) :
    (do let accepted ← dnf_decide left right fuel
        let first ← dnf_countermodel left right (fuel + 9)
        let present ← dnf_has left first.toUInt32 fuel
        let covered ← clause_covered right first (fuel + 9)
        pure (if accepted then first == 0 else present && !covered)) = some true := by
  simp [dnf_decide, dnf_countermodel, dnf_countermodel.loop1, dnf_covered, dnf_has,
    clause_covered, clause_covered.loop1, clause_implies, bind, pure,
    Option.bind, merge_some]
  split <;> bv_decide

end Oak.BoundedLattice
