/-!
The self-hosted solver compares aggregate values with a bounded stack of
child cursors (`agg_eq`). Fix an assignment of the symbolic inputs. At a
scalar the local Boolean is its type's equality, at a sum it is tag equality,
and at a product it is true. A payload's comparisons are implications from
its enclosing tag guards. The child list contains all fields, elements or
payloads. This model concerns traversal of those obligations.
-/
namespace Oak.AggregateEquality

structure Obligations (α : Type) where
  localEq : Bool
  children : List α

inductive Agree (read : α → Obligations α) : α → Prop where
  | intro {x} : (read x).localEq = true →
      (∀ child ∈ (read x).children, Agree read child) → Agree read x

private theorem agree_iff (read : α → Obligations α) (x : α) :
    Agree read x ↔ (read x).localEq = true ∧ ∀ y ∈ (read x).children, Agree read y := by
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    exact .intro h hc

/-- A saved cursor is the suffix of siblings still owed, in source order. -/
private def push (xs : List α) (rest : List (List α)) :=
  if xs.isEmpty then rest else xs :: rest

private def pending (read : α → Obligations α) (stack : List (List α)) : Prop :=
  ∀ xs ∈ stack, ∀ x ∈ xs, Agree read x

private theorem pending_push (read : α → Obligations α) (xs : List α) (rest : List (List α)) :
    pending read (push xs rest) ↔ (∀ x ∈ xs, Agree read x) ∧ pending read rest := by
  cases xs <;> simp [pending, push]

/-- Running out of fuel or cursor slots produces no verdict. The last child
    reuses its parent's slot. Empty child lists need no stack entry. -/
def run (read : α → Obligations α) (capacity : Nat) :
    Nat → Bool → List (List α) → Option Bool
  | _, acc, [] => some acc
  | 0, _, _ :: _ => none
  | fuel + 1, acc, [] :: rest => run read capacity fuel acc rest
  | fuel + 1, acc, (x :: siblings) :: rest =>
    let next := push (read x).children (push siblings rest)
    if next.length ≤ capacity then run read capacity fuel (acc && (read x).localEq) next
    else none

/-- Every reported verdict accounts for the whole pending traversal. -/
theorem run_exact (read : α → Obligations α) (capacity fuel : Nat) (acc : Bool)
    (stack : List (List α)) (answer : Bool) (h : run read capacity fuel acc stack = some answer) :
    answer = true ↔ acc = true ∧ pending read stack := by
  induction fuel generalizing acc stack with
  | zero =>
    cases stack with
    | nil => simp [run] at h; simp [← h, pending]
    | cons => simp [run] at h
  | succ fuel ih =>
    cases stack with
    | nil => simp [run] at h; simp [← h, pending]
    | cons xs rest =>
      cases xs with
      | nil =>
        have h' := ih acc rest h
        simpa [pending] using h'
      | cons x siblings =>
        simp only [run] at h
        split at h
        · rw [ih _ _ h, pending_push, pending_push, Bool.and_eq_true]
          simp only [pending, List.mem_cons, forall_eq_or_imp, agree_iff read x]
          simp only [and_assoc]
        · contradiction

theorem root_exact (read : α → Obligations α) (capacity fuel : Nat) (root : α)
    (answer : Bool) (h : run read capacity fuel true [[root]] = some answer) :
    answer = true ↔ Agree read root := by
  simpa [pending] using run_exact read capacity fuel true [[root]] answer h

end Oak.AggregateEquality
