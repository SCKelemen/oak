import Oak.SpanForward

/-! Ordered, finite quantifiers. The body may update arbitrary state and may
trap. The source visits the lexicographic product until a body settles the
result. The lowering nests one loop per binder and guards every iteration
with the current result. The state may include an observable event trace. -/

namespace Oak.QuantifierExecution
open Oak.SpanForward

/-- The empty product contains one assignment, including when there are
no binders. A binder with an empty domain gives no assignments. -/
def assignments : List (List α) → List (List α)
  | [] => [[]]
  | domain :: rest => domain.flatMap fun x => (assignments rest).map (x :: ·)

def source (initial : Bool) (body : α → Action σ Bool) : List α → Action σ Bool
  | [], s => .value s initial
  | x :: xs, s => match body x s with
    | .trap t => .trap t
    | .value t b => if b == initial then source initial body xs t else .value t b

def step (initial : Bool) (body : α → Action σ Bool)
    (acc : Outcome σ Bool) (x : α) : Outcome σ Bool :=
  match acc with
  | .trap t => .trap t
  | .value t b => if b == initial then body x t else .value t b

theorem trap_stops (initial : Bool) (body : α → Action σ Bool) (xs : List α) (s : σ) :
    xs.foldl (step initial body) (.trap s) = .trap s := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem decided_stops (initial b : Bool) (different : b ≠ initial)
    (body : α → Action σ Bool) (xs : List α) (s : σ) :
    xs.foldl (step initial body) (.value s b) = .value s b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [step, different] using ih

theorem flat_correct (initial : Bool) (body : α → Action σ Bool) (xs : List α) (s : σ) :
    xs.foldl (step initial body) (.value s initial) = source initial body xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : body x s with
    | trap t => simp [step, source, h, trap_stops]
    | value t b =>
      by_cases hb : b = initial
      · subst b; simp [step, source, h, ih]
      · simp [step, source, h, hb, decided_stops]

/-- One counted loop per binder. Later iterations cannot evaluate the body
after a deciding result or trap. -/
def nested (advance : β → List α → β) : List (List α) → β → β
  | [], acc => advance acc []
  | domain :: rest, acc => domain.foldl
      (fun current x => nested (fun v xs => advance v (x :: xs)) rest current) acc

theorem nested_flat (advance : β → List α → β) (domains : List (List α)) (acc : β) :
    nested advance domains acc = (assignments domains).foldl advance acc := by
  induction domains generalizing advance acc with
  | nil => rfl
  | cons domain rest ih =>
    simp only [nested, assignments, List.foldl_flatMap, List.foldl_map]
    congr 1
    funext v x
    exact ih _ _

/-- Universal and existential quantification agree with ordered execution
for all body effects, domains, and initial states. -/
theorem correct (universal : Bool) (body : List α → Action σ Bool)
    (domains : List (List α)) (s : σ) :
    nested (step universal body) domains (.value s universal) =
      source universal body (assignments domains) s := by
  rw [nested_flat, flat_correct]

/-- Numeric page storage gives a binder the same value as the linear
domain. The bound on rank is the loop guard in the evaluator. -/
theorem page_value (first : Int) (rank : Nat) :
    first + (↑((rank / 64) * 64) : Int) + ↑(rank % 64) = first + ↑rank := by
  have h : (rank / 64) * 64 + rank % 64 = rank := by omega
  omega

end Oak.QuantifierExecution
