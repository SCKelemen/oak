import Oak.SpanForward

/-! Left-to-right source operands and the C backend's deferred total reads.
An action can stop with an observable intermediate state. A captured action
runs when encountered in source order. A deferred read has no effects and is
evaluated against the final state when the C operator or call consumes it.
The stability hypothesis is required only for actions to the read's right. -/

namespace Oak.OperandSequencing
open Oak.SpanForward

inductive Operand (σ α : Type) where
  | capture (action : Action σ α)
  | defer (read : σ → α)

def prepend (x : α) : Outcome σ (List α) → Outcome σ (List α)
  | .trap s => .trap s
  | .value s xs => .value s (x :: xs)

def source : List (Operand σ α) → Action σ (List α)
  | [], s => .value s []
  | .capture action :: rest, s =>
      thenDo action (fun x t => prepend x (source rest t)) s
  | .defer read :: rest, s => prepend (read s) (source rest s)

def staged : List (Operand σ α) → Action σ (List (σ → α))
  | [], s => .value s []
  | .capture action :: rest, s =>
      thenDo action (fun x t => prepend (fun _ => x) (staged rest t)) s
  | .defer read :: rest, s => prepend read (staged rest s)

def finish : Outcome σ (List (σ → α)) → Outcome σ (List α)
  | .trap s => .trap s
  | .value s reads => .value s (reads.map (fun r => r s))

def Preserves (read : σ → β) : Operand σ α → Prop
  | .capture act => ∀ s t x, act s = .value t x → read t = read s
  | .defer _ => True

/-- Each deferred expression reads the same value across every successful
later capture. Trapping actions need no stability contract on their exit. -/
def Valid : List (Operand σ α) → Prop
  | [] => True
  | .capture _ :: rest => Valid rest
  | .defer read :: rest => (∀ op ∈ rest, Preserves read op) ∧ Valid rest

theorem reads_stable {read : σ → β} {ops : List (Operand σ α)}
    (h : ∀ op ∈ ops, Preserves read op) {s t xs}
    (run : staged ops s = .value t xs) : read t = read s := by
  induction ops generalizing s t xs with
  | nil => simp [staged] at run; exact congrArg read run.1.symm
  | cons op rest ih =>
    have suffix : ∀ item ∈ rest, Preserves read item :=
      fun item hm => h item (List.mem_cons_of_mem _ hm)
    cases op with
    | defer r =>
      cases hr : staged rest s <;> simp [staged, hr, prepend] at run
      rcases run with ⟨rfl, rfl⟩
      exact ih suffix hr
    | capture act =>
      have frame := h (.capture act) (by simp)
      cases ha : act s with
      | trap u => simp [staged, thenDo, ha] at run
      | value u x =>
        cases hr : staged rest u <;> simp [staged, thenDo, ha, hr, prepend] at run
        rcases run with ⟨rfl, rfl⟩
        exact (ih suffix hr).trans (frame s u x ha)

/-- Staging preserves the return values in operand order and the final
state on success, and preserves the first trap and its complete state. -/
theorem correct (ops : List (Operand σ α)) (h : Valid ops) (s : σ) :
    finish (staged ops s) = source ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | defer r =>
      obtain ⟨frame, valid⟩ := h
      have tail := ih valid s
      cases run : staged rest s with
      | trap t => simp [finish, run] at tail; simp [source, staged, run, ← tail, prepend, finish]
      | value t xs =>
        have stable := reads_stable frame run
        simp [finish, run] at tail
        simp [source, staged, run, ← tail, prepend, finish, stable]
    | capture act =>
      cases ha : act s with
      | trap t => simp [source, staged, thenDo, ha, finish]
      | value t x =>
        have tail := ih h t
        cases run : staged rest t <;>
          simp [finish, run] at tail <;> simp [source, staged, thenDo, ha, run, ← tail, prepend, finish]

end Oak.OperandSequencing
