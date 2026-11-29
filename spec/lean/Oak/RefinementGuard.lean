import Oak.LoweringRefinement

/-! # Definedness of scalar refinement guards

Static discharge can erase an entire disjunction. Oak evaluates its left
operand first, including possible arithmetic traps. These rules witness
a total scalar subexpression in the verifier's existing typed core.
Literal-divisor and shift-count premises reflect `predicateAlwaysDefined`
in `typechecker/discharge.go`. -/

namespace Oak.RefinementGuard

open Oak.LoweringRefinement

variable {P : Params} {S : Spans} {Γ : Locals}

/-- The pure scalar expressions accepted as always defined. A shift needs
a count in range in the source even though the core bit operation itself
has a result for every count. -/
inductive Total : {t : Ty} → Expr P S Γ t → Prop
  | lit (t : Ty) (v : BitVec t.width) : Total (.lit t v)
  | var {t x} (h : resolve P Γ x = some t) : Total (.var t x h)
  | arith (op : ArithOp) {t} {a b : Expr P S Γ t} : Total a → Total b → Total (.arith op a b)
  | bit (op : BitOp) {t} {a b : Expr P S Γ t} (hu : t.signed = false)
      (_ : op ≠ .shl ∧ op ≠ .shr) : Total a → Total b → Total (.bit op a b hu)
  | shift (op : BitOp) {t} {a : Expr P S Γ t} (hu : t.signed = false)
      (count : BitVec t.width) (_ : op = .shl ∨ op = .shr) (_ : count.toNat < t.width) :
      Total a → Total (.bit op a (.lit t count) hu)
  | divRem (op : DivOp) {t} {a : Expr P S Γ t} (k : BitVec t.width) (_ : k ≠ 0) :
      Total a → Total (.divRem op a (.lit t k))
  | neg {t} {a : Expr P S Γ t} : Total a → Total (.neg a)
  | not {t} {a : Expr P S Γ t} : Total a → Total (.not a)
  | conv {s} (t : Ty) {a : Expr P S Γ s} : Total a → Total (.conv t a)
  | cmp (op : CmpOp) {t} {a b : Expr P S Γ t} : Total a → Total b → Total (.cmp op a b)
  | cond {t} {c : Expr P S Γ .bool} {a b : Expr P S Γ t} :
      Total c → Total a → Total b → Total (.ite c a b)

/-- The constructors above give a value at every valuation and fuel. -/
theorem Total.defined {t} {e : Expr P S Γ t} (h : Total e) (ρ : Env) (l : Vals) (fuel : Nat) :
    ∃ v, evalX e ρ l fuel = some v := by
  induction h with
  | lit | var => exact ⟨_, rfl⟩
  | arith _ _ _ ha hb | bit _ _ _ _ _ ha hb | cmp _ _ _ ha hb =>
    obtain ⟨_, hx⟩ := ha
    obtain ⟨_, hy⟩ := hb
    simp [evalX, hx, hy] <;> exact ⟨_, rfl⟩
  | shift _ _ _ _ _ _ ha | neg _ ha | not _ ha | conv _ _ ha =>
    obtain ⟨_, hx⟩ := ha
    simp [evalX, hx]
  | divRem _ _ ne _ ha =>
    obtain ⟨_, hx⟩ := ha
    simp [evalX, hx]
    exact ne
  | cond _ _ _ hc ha hb =>
    obtain ⟨v, hv⟩ := hc
    simp only [evalX, hv, Option.bind_some]
    split <;> assumption

/-- Short-circuit disjunction evaluates the left even when the right is true. -/
def shortOr (a b : Expr P S Γ .bool) : Expr P S Γ .bool := .ite a (.lit .bool 1) b

theorem shortOr_left_true (a b : Expr P S Γ .bool) (ρ : Env) (l : Vals) (fuel : Nat)
    (ha : evalX a ρ l fuel = some 1) : evalX (shortOr a b) ρ l fuel = some 1 := by
  simp [shortOr, evalX, ha]

/-- If the right is known true, elision preserves evaluation exactly when
the left has a value. This quantifies arbitrary partial core expressions. -/
theorem shortOr_right_true_iff (a b : Expr P S Γ .bool) (ρ : Env) (l : Vals) (fuel : Nat)
    (hb : evalX b ρ l fuel = some 1) :
    evalX (shortOr a b) ρ l fuel = some 1 ↔ ∃ v, evalX a ρ l fuel = some v := by
  cases h : evalX a ρ l fuel with
  | none => simp [shortOr, evalX, h]
  | some v => simp [shortOr, evalX, h, hb]

theorem shortOr_total_right_true (a b : Expr P S Γ .bool) (ρ : Env) (l : Vals) (fuel : Nat)
    (ha : Total a) (hb : evalX b ρ l fuel = some 1) : evalX (shortOr a b) ρ l fuel = some 1 :=
  (shortOr_right_true_iff a b ρ l fuel hb).2 (ha.defined ρ l fuel)

end Oak.RefinementGuard
