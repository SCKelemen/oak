import Oak.LoweringRefinement

/-! # Unsigned scalar elaboration

The surface fragment has typed unsigned literals, parameters, widening,
wrapping addition, subtraction and multiplication, and bitwise and/or/xor.
Arithmetic promotes to the wider operand. Bitwise operands must agree in
width. Every successful elaboration produces the intrinsically typed
`Oak.LoweringRefinement.Expr` used by the verifier's correspondence proof.
The surface meaning uses unbounded natural numbers. -/

namespace Oak.ScalarElaboration

open Oak.LoweringRefinement

inductive Width | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

def Width.ty : Width → Ty
  | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64

@[simp] theorem Width.unsigned (w : Width) : w.ty.signed = false := by cases w <;> rfl

def Width.widest (a b : Width) := if a.ty.width ≤ b.ty.width then b else a

theorem Width.le_widest_left (a b : Width) : a.ty.width ≤ (a.widest b).ty.width := by
  cases a <;> cases b <;> decide

theorem Width.le_widest_right (a b : Width) : b.ty.width ≤ (a.widest b).ty.width := by
  cases a <;> cases b <;> decide

inductive Op | add | sub | mul | and | or | xor
  deriving DecidableEq, Repr

def Op.bitwise : Op → Bool
  | .and | .or | .xor => true
  | _ => false

inductive Surface
  | lit (w : Width) (value : Nat)
  | var (name : String)
  | widen (w : Width) (arg : Surface)
  | bin (op : Op) (left right : Surface)
  deriving Repr

abbrev Context := String → Option Width

def context (entries : List (String × Width)) : Context := fun name =>
  (entries.find? (fun entry => entry.1 = name)).map (·.2)

def params (Γ : Context) : Params := fun name => (Γ name).map Width.ty

structure Checked (Γ : Context) where
  width : Width
  expr : X (params Γ) sp0 width.ty

/-- The type checker chooses one operation width. Both operands are
converted to this width at the operation, after their own evaluation. -/
def adapt {Γ : Context} (c : Checked Γ) (w : Width) : X (params Γ) sp0 w.ty :=
  if h : c.width = w then h ▸ c.expr else .conv w.ty c.expr

def binary {Γ : Context} (op : Op) (w : Width) (a b : X (params Γ) sp0 w.ty) :
    X (params Γ) sp0 w.ty :=
  match op with
  | .add => .arith .add a b | .sub => .arith .sub a b | .mul => .arith .mul a b
  | .and => .bit .and a b w.unsigned
  | .or => .bit .or a b w.unsigned
  | .xor => .bit .xor a b w.unsigned

def elaborate (Γ : Context) : Surface → Option (Checked Γ)
  | .lit w n =>
    if n < 2 ^ w.ty.width then some ⟨w, .lit w.ty (BitVec.ofNat w.ty.width n)⟩ else none
  | .var x =>
    match h : Γ x with
    | none => none
    | some w => some ⟨w, .var w.ty x (by simp [resolve, params, h])⟩
  | .widen w arg => (elaborate Γ arg).bind fun a =>
    if a.width.ty.width ≤ w.ty.width then some ⟨w, .conv w.ty a.expr⟩ else none
  | .bin op left right => (elaborate Γ left).bind fun a => (elaborate Γ right).bind fun b =>
    if op.bitwise && a.width != b.width then none
    else
      let w := a.width.widest b.width
      some ⟨w, binary op w (adapt a w) (adapt b w)⟩

/-- The mathematical result at the operation width. Subtraction is modulo
the width, even when the right operand exceeds the left operand. -/
def Op.natural (op : Op) (w : Width) (a b : Nat) : Nat :=
  let modulus := 2 ^ w.ty.width
  match op with
  | .add => (a + b) % modulus
  | .sub => (modulus - b + a) % modulus
  | .mul => (a * b) % modulus
  | .and => a &&& b | .or => a ||| b | .xor => a ^^^ b

/-- The source rules are independent of the core constructors and
interpreter. A parameter supplies the low bits of its given input. -/
inductive Eval (Γ : Context) (ρ : Env) : Surface → Width → Nat → Prop where
  | lit (w n) (fit : n < 2 ^ w.ty.width) : Eval Γ ρ (.lit w n) w n
  | var (x w) (bound : Γ x = some w) : Eval Γ ρ (.var x) w (ρ x % 2 ^ w.ty.width)
  | widen {e a n} (w) (arg : Eval Γ ρ e a n) (fits : a.ty.width ≤ w.ty.width) :
    Eval Γ ρ (.widen w e) w n
  | bin {l r a b m n} (op) (left : Eval Γ ρ l a m) (right : Eval Γ ρ r b n)
      (compatible : ¬(op.bitwise && a != b) = true) :
    Eval Γ ρ (.bin op l r) (a.widest b) (op.natural (a.widest b) m n)

private theorem conv_keeps_value (a w : Width) (h : a.ty.width ≤ w.ty.width)
    (v : BitVec a.ty.width) : (convX a.ty w.ty v).toNat = v.toNat := by
  unfold convX
  simp only [Width.unsigned, Bool.false_eq_true, ↓reduceIte, ite_self]
  exact BitVec.toNat_setWidth_of_le h

private theorem eval_adapt {Γ : Context} (c : Checked Γ) (w : Width)
    (h : c.width.ty.width ≤ w.ty.width) (ρ : Env) (v : BitVec c.width.ty.width)
    (hv : evalX c.expr ρ (fun _ => 0) 0 = some v) :
    ∃ y, evalX (adapt c w) ρ (fun _ => 0) 0 = some y ∧ y.toNat = v.toNat := by
  unfold adapt
  split
  · rename_i heq
    subst w
    exact ⟨v, hv, rfl⟩
  · exact ⟨convX c.width.ty w.ty v, by simp [evalX, hv], conv_keeps_value _ _ h v⟩

private theorem eval_binary {Γ : Context} (op : Op) (w : Width)
    (a b : X (params Γ) sp0 w.ty) (ρ : Env) (x y : BitVec w.ty.width)
    (hx : evalX a ρ (fun _ => 0) 0 = some x)
    (hy : evalX b ρ (fun _ => 0) 0 = some y) :
    ∃ v, evalX (binary op w a b) ρ (fun _ => 0) 0 = some v ∧
      v.toNat = op.natural w x.toNat y.toNat := by
  cases op <;> simp [binary, evalX, hx, hy, arithX, bitX, Op.natural]

/-- Every accepted surface expression has a core inhabitant at the
inferred width. At every parameter valuation the core returns its
mathematical source result. The proof is structural in the surface term. -/
theorem elaborate_sound (Γ : Context) (s : Surface) (c : Checked Γ)
    (hc : elaborate Γ s = some c) (ρ : Env) :
    ∃ v, evalX c.expr ρ (fun _ => 0) 0 = some v ∧ Eval Γ ρ s c.width v.toNat := by
  induction s generalizing c with
  | lit w n =>
    simp only [elaborate] at hc
    split at hc
    · rename_i fit
      cases Option.some.inj hc
      exact ⟨_, rfl, by simpa [Nat.mod_eq_of_lt fit] using Eval.lit (Γ := Γ) (ρ := ρ) w n fit⟩
    · contradiction
  | var x =>
    simp only [elaborate] at hc
    split at hc
    · contradiction
    · rename_i w bound
      cases Option.some.inj hc
      exact ⟨_, rfl, Eval.var x w bound⟩
  | widen w arg ih =>
    simp only [elaborate, Option.bind_eq_some_iff] at hc
    obtain ⟨a, ha, result⟩ := hc
    split at result <;> try contradiction
    rename_i fits
    cases Option.some.inj result
    obtain ⟨v, hv, hs⟩ := ih a ha
    exact ⟨convX a.width.ty w.ty v, by simp [evalX, hv],
      by simpa [conv_keeps_value _ _ fits v] using Eval.widen w hs fits⟩
  | bin op l r il ir =>
    simp only [elaborate, Option.bind_eq_some_iff] at hc
    obtain ⟨a, ha, b, hb, result⟩ := hc
    split at result <;> try contradiction
    rename_i compat
    cases Option.some.inj result
    obtain ⟨x, hx, hsx⟩ := il a ha
    obtain ⟨y, hy, hsy⟩ := ir b hb
    let w := a.width.widest b.width
    obtain ⟨xx, hxx, hnx⟩ := eval_adapt a w (Width.le_widest_left ..) ρ x hx
    obtain ⟨yy, hyy, hny⟩ := eval_adapt b w (Width.le_widest_right ..) ρ y hy
    obtain ⟨v, hv, hn⟩ := eval_binary op w _ _ ρ xx yy hxx hyy
    exact ⟨v, hv, by rw [hn, hnx, hny]; exact Eval.bin op hsx hsy compat⟩

/-- Every derivable source judgment elaborates at its declared width. -/
theorem Eval.elaborates {Γ ρ s w n} (h : Eval Γ ρ s w n) :
    ∃ c, elaborate Γ s = some c ∧ c.width = w := by
  induction h with
  | lit w n fit => simp [elaborate, fit]
  | var x w bound =>
    unfold elaborate
    split <;> simp_all
  | widen w _ fits ih =>
    obtain ⟨a, ha, hw⟩ := ih
    simp [elaborate, ha, hw, fits]
  | bin op _ _ compat il ir =>
    obtain ⟨a, ha, hwa⟩ := il
    obtain ⟨b, hb, hwb⟩ := ir
    have permitted : ¬(op.bitwise && a.width != b.width) = true := by
      simpa only [hwa, hwb] using compat
    simp only [elaborate, ha, hb, Option.bind_some, if_neg permitted]
    exact ⟨_, rfl, by change a.width.widest b.width = _; rw [hwa, hwb]⟩

/-- The mathematical rules determine one width and one result. -/
theorem Eval.deterministic {Γ ρ s w n} (h : Eval Γ ρ s w n) :
    ∀ {w' n'}, Eval Γ ρ s w' n' → w = w' ∧ n = n' := by
  induction h with
  | lit _ _ _ => intro _ _ other; cases other; exact ⟨rfl, rfl⟩
  | var _ _ bound =>
    intro _ _ other
    cases other with
    | var _ _ bound' => cases Option.some.inj (bound.symm.trans bound'); exact ⟨rfl, rfl⟩
  | widen _ _ _ ih =>
    intro _ _ other
    cases other with
    | widen _ arg _ => exact ⟨rfl, (ih arg).2⟩
  | bin _ _ _ _ il ir =>
    intro _ _ other
    cases other with
    | bin _ left right _ =>
      obtain ⟨rfl, rfl⟩ := il left
      obtain ⟨rfl, rfl⟩ := ir right
      exact ⟨rfl, rfl⟩

private theorem lower_adapt {Γ : Context} (c : Checked Γ) (w : Width) (t : Term)
    (ht : lowerT σ0 c.expr = some t) : ∃ out, lowerT σ0 (adapt c w) = some out := by
  unfold adapt
  split
  · rename_i heq
    subst w
    exact ⟨t, ht⟩
  · simp [lowerT, ht]

/-- Every checked expression in this fragment also lowers to a verifier
term. The existing lowering theorem then identifies its value with the
unbounded source semantics in every parameter environment. -/
theorem elaborate_lowers (Γ : Context) (s : Surface) (c : Checked Γ)
    (hc : elaborate Γ s = some c) : ∃ t, lowerT σ0 c.expr = some t := by
  induction s generalizing c with
  | lit w n =>
    simp only [elaborate] at hc
    split at hc <;> try contradiction
    cases Option.some.inj hc
    simp [lowerT]
  | var x =>
    simp only [elaborate] at hc
    split at hc <;> try contradiction
    cases Option.some.inj hc
    simp [lowerT]
  | widen w arg ih =>
    simp only [elaborate, Option.bind_eq_some_iff] at hc
    obtain ⟨a, ha, result⟩ := hc
    split at result <;> try contradiction
    cases Option.some.inj result
    obtain ⟨t, ht⟩ := ih a ha
    simp [lowerT, ht]
  | bin op l r il ir =>
    simp only [elaborate, Option.bind_eq_some_iff] at hc
    obtain ⟨a, ha, b, hb, result⟩ := hc
    split at result <;> try contradiction
    cases Option.some.inj result
    obtain ⟨x, hx⟩ := il a ha
    obtain ⟨y, hy⟩ := ir b hb
    let w := a.width.widest b.width
    obtain ⟨xx, hxx⟩ := lower_adapt a w x hx
    obtain ⟨yy, hyy⟩ := lower_adapt b w y hy
    change ∃ t, lowerT σ0 (binary op w (adapt a w) (adapt b w)) = some t
    cases op <;> simp [binary, lowerT, hxx, hyy]

theorem source_to_verifier (Γ : Context) (s : Surface) (c : Checked Γ)
    (hc : elaborate Γ s = some c) :
    ∃ t, lowerT σ0 c.expr = some t ∧ ∀ ρ, Eval Γ ρ s c.width (t.eval ρ) := by
  obtain ⟨t, ht⟩ := elaborate_lowers Γ s c hc
  refine ⟨t, ht, fun ρ => ?_⟩
  obtain ⟨v, hv, hs⟩ := elaborate_sound Γ s c hc ρ
  rw [lowerT_eval c.expr σ0 ρ (fun _ => 0) 0 t v (Agree.empty ..) ht hv]
  exact hs

end Oak.ScalarElaboration
