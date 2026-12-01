import Oak.Stdlib.ComparatorCheckExtracted

namespace Oak.Stdlib.ComparatorCheck

/-- All nine observations made by the law on the three input positions. -/
structure Observations where
  aa : Ordering
  bb : Ordering
  cc : Ordering
  ab : Ordering
  ba : Ordering
  bc : Ordering
  cb : Ordering
  ca : Ordering
  ac : Ordering
  deriving DecidableEq

private def flip : Ordering → Ordering
  | .Less => .Greater
  | .Equal => .Equal
  | .Greater => .Less

def rankOrder (x y : Fin 3) : Ordering :=
  if x < y then .Less else if x = y then .Equal else .Greater

/-- A table induced by three ranks. Equal ranks allow distinct inputs to tie. -/
def ranked (x y z : Fin 3) : Observations :=
  ⟨rankOrder x x, rankOrder y y, rankOrder z z, rankOrder x y, rankOrder y x,
   rankOrder y z, rankOrder z y, rankOrder z x, rankOrder x z⟩

private def triangle (ab bc ca : Ordering) : Bool :=
  ((ab == .Less || bc == .Less || ca == .Less) ==
   (ab == .Greater || bc == .Greater || ca == .Greater))

private theorem triangle_iff (ab bc ca : Ordering) :
    triangle ab bc ca = true ↔ ∃ x y z : Fin 3,
      ab = rankOrder x y ∧ bc = rankOrder y z ∧ ca = rankOrder z x := by
  cases ab <;> cases bc <;> cases ca <;> decide

private theorem diag (x : Fin 3) : rankOrder x x = .Equal := by simp [rankOrder]
private theorem reversed : ∀ x y : Fin 3, rankOrder y x = flip (rankOrder x y) := by decide

private theorem unequal_test (x : Ordering) : (x != .Equal) = decide (x ≠ .Equal) := by
  cases x <;> rfl
private theorem reverse_test (x y : Ordering) (fuel : Nat) :
    reversed_pair x y fuel = some (decide (y = flip x)) := by cases x <;> cases y <;> rfl

/-- Passing the extracted Oak checker is equivalent to realizing all nine
observations by comparing three ranks. This covers every possible table,
including callbacks which disagree with themselves or in reverse. -/
theorem passes_iff_ranked (t : Observations) (fuel : Nat) :
    check_orders t.aa t.bb t.cc t.ab t.ba t.bc t.cb t.ca t.ac fuel = some 0 ↔
      ∃ x y z : Fin 3, t = ranked x y z := by
  have criteria :
      check_orders t.aa t.bb t.cc t.ab t.ba t.bc t.cb t.ca t.ac fuel = some 0 ↔
      t.aa = .Equal ∧ t.bb = .Equal ∧ t.cc = .Equal ∧ t.ba = flip t.ab ∧
      t.cb = flip t.bc ∧ t.ac = flip t.ca ∧ triangle t.ab t.bc t.ca = true := by
    simp only [check_orders, comparator_clause, unequal_test, reverse_test,
      decide_eq_true_eq, Bool.not_eq_true']
    repeat' split <;> simp_all [case_clause, CLAUSE_REFLEXIVE, CLAUSE_REVERSE, CLAUSE_TRANSITIVE, triangle]
  rw [criteria, triangle_iff]
  constructor
  · rintro ⟨aa, bb, cc, ba, cb, ac, x, y, z, ab, bc, ca⟩
    exact ⟨x, y, z, by
      cases t
      simp_all [ranked, diag, reversed x y, reversed y z, reversed z x]⟩
  · rintro ⟨x, y, z, rfl⟩
    exact ⟨diag x, diag y, diag z, reversed x y, reversed y z, reversed z x, x, y, z, rfl, rfl, rfl⟩

end Oak.Stdlib.ComparatorCheck
