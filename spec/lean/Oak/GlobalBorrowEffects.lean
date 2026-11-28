import Oak.BorrowStateRefinement

namespace Oak.GlobalBorrowEffects

open Oak.BorrowStateRefinement (ConcreteState)

/-- The three entries in a global effect summary mirror an absent map key,
    a present read, and a present write in borrowchecker/global_effects.go. -/
inductive Access where
  | read | write
  deriving DecidableEq

def covers : Option Access → Access → Prop
  | some .write, _ | some .read, .read => True
  | _, _ => False

def merge : Option Access → Option Access → Option Access
  | some .write, _ | _, some .write => some .write
  | some .read, _ | _, some .read => some .read
  | none, none => none

theorem merge_covers (a b : Option Access) (use : Access) :
    covers (merge a b) use ↔ covers a use ∨ covers b use := by
  cases a with
  | none => cases b with
    | none => cases use <;> simp [covers, merge]
    | some y => cases y <;> cases use <;> simp [covers, merge]
  | some x => cases b with
    | none => cases x <;> cases use <;> simp [covers, merge]
    | some y => cases x <;> cases y <;> cases use <;> simp [covers, merge]

/-- Reach a direct access through any finite call chain, including one
    that revisits a function. An unknown call must conservatively include
    every access allowed by its external contract. -/
inductive Reachable (calls : F → F → Prop) (direct : F → O → Access → Prop) :
    F → O → Access → Prop where
  | here : direct f o a → Reachable calls direct f o a
  | via : calls f g → Reachable calls direct g o a → Reachable calls direct f o a

/-- The compiler accumulates direct effects and merges callee effects until
    no entry changes. These are its two fixed-point obligations. -/
theorem reachable_covered {calls : F → F → Prop} {direct : F → O → Access → Prop}
    (summary : F → O → Option Access)
    (localSound : ∀ f o a, direct f o a → covers (summary f o) a)
    (closed : ∀ f g o a, calls f g → covers (summary g o) a → covers (summary f o) a)
    (h : Reachable calls direct f o a) : covers (summary f o) a := by
  induction h with
  | here h => exact localSound _ _ _ h
  | via edge _ ih => exact closed _ _ _ _ edge ih

def allowed : ConcreteState → Access → Bool
  | .free, _ | .sharedRead, .read => true
  | _, _ => false

def admitSummary (state : ConcreteState) : Option Access → Bool
  | none => true
  | some access => allowed state access

theorem call_respects_live_loan {calls : F → F → Prop} {direct : F → O → Access → Prop}
    (summary : F → O → Option Access)
    (localSound : ∀ f o a, direct f o a → covers (summary f o) a)
    (closed : ∀ f g o a, calls f g → covers (summary g o) a → covers (summary f o) a)
    (h : Reachable calls direct f o a) (state : ConcreteState)
    (admitted : admitSummary state (summary f o) = true) : allowed state a = true := by
  have coverage := reachable_covered summary localSound closed h
  cases he : summary f o with
  | none => simp [he, covers] at coverage
  | some effect =>
    cases effect <;> cases a <;> cases state <;>
      simp_all [covers, admitSummary, allowed]

end Oak.GlobalBorrowEffects
