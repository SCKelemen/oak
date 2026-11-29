namespace Oak.DeferredExit

/-- An ordinary statement advances the program point. Scheduling an action
does not advance it: the parser removes the defer from the ordinary prefix. -/
inductive Step (α : Type)
  | work
  | schedule (action : α)

/-- Source semantics for a return at the given ordinary statement.
The actions run as the enclosing stack unwinds. -/
def source {α : Type} : List (Step α) → Nat → List α
  | [], _ => []
  | .work :: _, 0 => []
  | .work :: xs, n+1 => source xs n
  | .schedule a :: xs, n => source xs n ++ [a]

/-- Source registration boundaries stored in LIFO order by desugarDefers. -/
def lowered {α : Type} : List (Step α) → List (Nat × α)
  | [] => []
  | .work :: xs => (lowered xs).map fun (n, a) => (n+1,a)
  | .schedule a :: xs => lowered xs ++ [(0, a)]

/-- The parser's loop-return frame visits the stored suffix in order,
keeping an action when its registration boundary precedes the exit. -/
def emit {α : Type} (point : Nat) : List (Nat × α) → List α
  | [] => []
  | (n, a) :: xs => if n ≤ point then a :: emit point xs else emit point xs

private theorem emit_append {α : Type} (n : Nat) (xs ys : List (Nat × α)) :
    emit n (xs ++ ys) = emit n xs ++ emit n ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨p, a⟩; by_cases h : p ≤ n <;> simp [emit, h, ih]

private theorem emit_shift_zero {α : Type} (xs : List (Nat × α)) :
    emit 0 (xs.map fun (n,a) => (n+1,a)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨p, a⟩; simp [emit, ih]

private theorem emit_shift_succ {α : Type} (point : Nat) (xs : List (Nat × α)) :
    emit (point+1) (xs.map fun (n,a) => (n+1,a)) = emit point xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨p, a⟩; simp [emit, ih]

theorem unwind_correct {α : Type} (steps : List (Step α)) (point : Nat) :
    emit point (lowered steps) = source steps point := by
  induction steps generalizing point with
  | nil => rfl
  | cons s xs ih =>
    cases s with
    | work => cases point <;> simp [source, lowered, emit_shift_zero, emit_shift_succ, ih]
    | schedule a => simp [source, lowered, emit_append, emit, ih]

/-- Unwinding any finite collection of frames in innermost-first order
preserves their complete observable trace, including repeated actions. -/
theorem nested_unwind_correct {α : Type} (frames : List (List (Step α) × Nat)) :
    frames.flatMap (fun (steps,point) => emit point (lowered steps)) =
      frames.flatMap (fun (steps,point) => source steps point) := by
  simp [unwind_correct]

end Oak.DeferredExit
