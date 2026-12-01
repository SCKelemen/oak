import Oak.ScalarElaboration
import Oak.ScalarTranslation

/-! Unsigned checked source and the raw claim and trap terms built by
`asm/scalar_source.go`. The frontend supplies checked parameter bindings
and expression widths. Arithmetic children evaluate at their own widths. -/

namespace Oak.ScalarSourceTerms

open Oak.LoweringRefinement Oak.ScalarElaboration

inductive Word (Γ : Context) : Width → Type where
  | lit (w : Width) (n : Nat) (fits : n < 2 ^ w.ty.width) : Word Γ w
  | var (w : Width) (x : String) (bound : Γ x = some w) : Word Γ w
  | widen (w : Width) {a} (e : Word Γ a) (fits : a.ty.width ≤ w.ty.width) : Word Γ w
  | add {a b} (l : Word Γ a) (r : Word Γ b) : Word Γ (a.widest b)

def Word.surface {Γ w} : Word Γ w → Surface
  | .lit w n _ => .lit w n
  | .var _ x _ => .var x
  | .widen w e _ => .widen w e.surface
  | .add l r => .bin .add l.surface r.surface

def Word.value {Γ w} (ρ : Env) : Word Γ w → Nat
  | .lit _ n _ => n
  | .var w x _ => ρ x % 2 ^ w.ty.width
  | .widen _ e _ => e.value ρ
  | .add (a := a) (b := b) l r => (l.value ρ + r.value ρ) % 2 ^ (a.widest b).ty.width

theorem Word.source_eval {Γ w} (ρ : Env) (e : Word Γ w) :
    Eval Γ ρ e.surface w (e.value ρ) := by
  induction e with
  | lit w n h => exact .lit w n h
  | var w x h => exact .var x w h
  | widen w _ h ih => exact .widen w ih h
  | add _ _ il ir => exact .bin .add il ir (by simp [Op.bitwise])

theorem Word.value_lt {Γ w} (ρ : Env) (e : Word Γ w) : e.value ρ < 2 ^ w.ty.width := by
  induction e with
  | lit w n h => exact h
  | var w x _ => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | widen w _ h ih => exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) h)
  | add => exact Nat.mod_lt _ (Nat.two_pow_pos _)

def widenTerm (t : Term) (w : Nat) : Term :=
  if t.width = w then t else .bin .or w t (.const 0 w)

@[simp] theorem widen_width (t : Term) (w : Nat) : (widenTerm t w).width = w := by
  unfold widenTerm
  split <;> simp_all

theorem widen_value (ρ : Env) (t : Term) (w : Nat) (fits : t.eval ρ < 2 ^ w) :
    (widenTerm t w).eval ρ = t.eval ρ := by
  unfold widenTerm
  split <;> simp [Term.eval, Term.evalBin, Nat.mod_eq_of_lt fits]

def Word.term {Γ w} : Word Γ w → Term
  | .lit w n _ => .const n w.ty.width
  | .var w x _ => .param x w.ty.width
  | .widen w e _ => widenTerm e.term w.ty.width
  | .add (a := a) (b := b) l r => .bin .add (a.widest b).ty.width l.term r.term

@[simp] theorem Word.term_width {Γ w} (e : Word Γ w) : e.term.width = w.ty.width := by
  cases e <;> simp [Word.term]

theorem Word.fits_at {Γ a} (e : Word Γ a) (ρ : Env) {w : Nat} (h : a.ty.width ≤ w) :
    e.value ρ < 2 ^ w := Nat.lt_of_lt_of_le (e.value_lt ρ) (Nat.pow_le_pow_right (by decide) h)

theorem Word.term_value {Γ w} (ρ : Env) (e : Word Γ w) : e.term.eval ρ = e.value ρ := by
  induction e with
  | lit w n h => simp [term, Term.eval, value, Nat.mod_eq_of_lt h]
  | var w x _ => rfl
  | widen w e h ih =>
    exact (widen_value ρ e.term _ (ih ▸ e.fits_at ρ h)).trans ih
  | add l r il ir =>
    simp [term, Term.eval, Term.evalBin, value, il, ir,
      Nat.mod_eq_of_lt (l.fits_at ρ (Width.le_widest_left ..)),
      Nat.mod_eq_of_lt (r.fits_at ρ (Width.le_widest_right ..))]

inductive Test (Γ : Context) where
  | literal (v : Bool)
  | cmp {a b} (op : CmpOp) (l : Word Γ a) (r : Word Γ b)

def Test.value {Γ} (ρ : Env) : Test Γ → Bool
  | .literal v => v
  | .cmp (a := a) (b := b) op l r =>
    let w := (a.widest b).ty.width
    cmpX false op (BitVec.ofNat w (l.value ρ)) (BitVec.ofNat w (r.value ρ))

def Test.term {Γ} : Test Γ → Term
  | .literal v => .const v.toNat 1
  | .cmp (a := a) (b := b) op l r =>
    let w := (a.widest b).ty.width
    .cmp (codeOf false op) 1 (widenTerm l.term w) (widenTerm r.term w)

private theorem cmp_eval (ρ : Env) (op : CmpOp) (l r : Term) {w} (hw : l.width = w) :
    (Term.cmp (codeOf false op) 1 l r).eval ρ =
      (cmpX false op (BitVec.ofNat w (l.eval ρ)) (BitVec.ofNat w (r.eval ρ))).toNat := by
  subst w
  simp only [Term.eval, codeOf_holds_unsigned]
  cases cmpX false op (BitVec.ofNat l.width (l.eval ρ)) (BitVec.ofNat l.width (r.eval ρ)) <;> rfl

theorem Test.term_value {Γ} (ρ : Env) (p : Test Γ) : p.term.eval ρ = (p.value ρ).toNat := by
  cases p with
  | literal v => cases v <;> rfl
  | cmp op l r =>
    simp only [Test.term, Test.value, cmp_eval ρ op _ _ (widen_width ..),
      widen_value _ _ _ ((l.term_value ρ) ▸ l.fits_at ρ (Width.le_widest_left ..)),
      widen_value _ _ _ ((r.term_value ρ) ▸ r.fits_at ρ (Width.le_widest_right ..)),
      Word.term_value]

/-- Boolean controls whose guards are total unsigned comparisons or literals.
An assertion precedes the tail expression in its checked block. -/
inductive Claim (Γ : Context) where
  | test (p : Test Γ)
  | assertThen (p : Test Γ) (body : Claim Γ)
  | branch (p : Test Γ) (yes no : Claim Γ)
  | orElse (p : Test Γ) (rhs : Claim Γ)

def Claim.value {Γ} (ρ : Env) : Claim Γ → Bool
  | .test p => p.value ρ
  | .assertThen _ body => body.value ρ
  | .branch p yes no => if p.value ρ then yes.value ρ else no.value ρ
  | .orElse p rhs => p.value ρ || rhs.value ρ

def Claim.traps {Γ} (ρ : Env) : Claim Γ → Bool
  | .test _ => false
  | .assertThen p body => !(p.value ρ) || body.traps ρ
  | .branch p yes no => if p.value ρ then yes.traps ρ else no.traps ρ
  | .orElse p rhs => !(p.value ρ) && rhs.traps ρ

def notTerm (p : Term) : Term := .bin .xor 1 p (.const 1 1)
def under (path : Option Term) (p : Term) : Term :=
  match path with
  | none => p
  | some t => .bin .and 1 t p

structure Roots where
  claim : Term
  traps : List Term
  deriving DecidableEq

def Claim.read {Γ} (path : Option Term) : Claim Γ → Roots
  | .test p => ⟨p.term, []⟩
  | .assertThen p body =>
    let b := body.read path
    ⟨b.claim, under path (notTerm p.term) :: b.traps⟩
  | .branch p yes no =>
    let y := yes.read (some (under path p.term))
    let n := no.read (some (under path (notTerm p.term)))
    ⟨.ite 1 p.term y.claim n.claim, y.traps ++ n.traps⟩
  | .orElse p rhs =>
    let r := rhs.read (some (under path (notTerm p.term)))
    ⟨.bin .or 1 p.term r.claim, r.traps⟩

def fires (ρ : Env) (t : Term) : Bool := t.eval ρ != 0
def active (ρ : Env) (path : Option Term) := path.all (fires ρ)

private theorem not_value {ρ t b} (h : Term.eval t ρ = Bool.toNat b) :
    (notTerm t).eval ρ = (!b).toNat := by cases b <;> simp [notTerm, Term.eval, Term.evalBin, h]

private theorem under_value {ρ t b} (path : Option Term)
    (hp : ∀ p ∈ path, p.eval ρ = (fires ρ p).toNat) (h : Term.eval t ρ = Bool.toNat b) :
    (under path t).eval ρ = (active ρ path && b).toNat := by
  cases path with
  | none => simp [under, active, h]
  | some p =>
    have hv := hp p (by simp)
    cases hb : fires ρ p <;> cases b <;> simp_all [under, active, Term.eval, Term.evalBin]

private theorem fires_of_value {ρ t b} (h : Term.eval t ρ = Bool.toNat b) :
    fires ρ t = b := by cases b <;> simp [fires, h]

private theorem boolPath {ρ t b} (h : Term.eval t ρ = Bool.toNat b) :
    ∀ p ∈ some t, p.eval ρ = (fires ρ p).toNat := by simpa [fires_of_value h] using h

@[simp] private theorem active_some (ρ t) : active ρ (some t) = fires ρ t := rfl

private theorem toNat_mod_two (b : Bool) : b.toNat % 2 = b.toNat := by cases b <;> rfl

theorem Claim.read_sound {Γ} (ρ : Env) (e : Claim Γ) (path : Option Term)
    (hp : ∀ p ∈ path, p.eval ρ = (fires ρ p).toNat) :
    (e.read path).claim.eval ρ = (e.value ρ).toNat ∧
    (e.read path).traps.any (fires ρ) = (active ρ path && e.traps ρ) := by
  induction e generalizing path with
  | test p => simp [read, value, traps, Test.term_value]
  | assertThen p body ih =>
    have ⟨hv, ht⟩ := ih path hp
    have hu := fires_of_value (under_value path hp (not_value (p.term_value ρ)))
    simp only [read, value, traps, List.any_cons, hv, ht, hu, Bool.and_or_distrib_left, and_self]
  | branch p yes no iy ino =>
    have hy := under_value path hp (p.term_value ρ)
    have hn := under_value path hp (not_value (p.term_value ρ))
    have ihy := iy _ (boolPath hy)
    have ihn := ino _ (boolPath hn)
    cases h : p.value ρ <;> cases a : active ρ path <;>
      simp [read, value, traps, Term.eval, p.term_value, h, ihy.1, ihn.1, ihy.2, ihn.2,
        fires_of_value hy, fires_of_value hn, a, toNat_mod_two]
  | orElse p rhs ih =>
    have hn := under_value path hp (not_value (p.term_value ρ))
    have ihr := ih _ (boolPath hn)
    cases h : p.value ρ <;> cases hr : rhs.value ρ <;>
      simp [read, value, traps, Term.eval, Term.evalBin, p.term_value, h, hr,
        ihr.1, ihr.2, fires_of_value hn, Bool.toNat]

/-- The observable source result. Assertions on an unevaluated path do not trap. -/
def Claim.outcome {Γ} (ρ : Env) (e : Claim Γ) : Option Bool :=
  if e.traps ρ then none else some (e.value ρ)

open Oak.RupCheck Oak.TseitinCNF Oak.CNFFinalObligation Oak.CNFTermRoot

/-- Compose a pinned source reader with the existing translation obligation.
The word-to-Boolean projection and its gate encoding are explicit premises. -/
theorem checked_source_outcome {Γ} (e : Claim Γ) (ρ : Env) (r : Roots)
    (pin : e.read none = r) (project : Term → BoolTerm)
    {events : List CNFBuilderTrace.AllocationEvent} {gates : List RawGate}
    (trace : CNFBuilderTrace.check events = some gates) (inputs : Assignment)
    (bits : ∀ t ∈ r.claim :: r.traps,
      (project t).eval (evalSequence gates inputs) = fires ρ t)
    {cTraps : List BoolTerm} {compiled : BoolTerm} {root : Root}
    (encoded : Encodes gates (ScalarTranslation.translationClaim
      (r.traps.map project) cTraps (project r.claim) compiled) root)
    (discharged : build [] root = .proven ∨ ∃ clause, build [] root = .pending clause ∧
      Accepted (databaseOfClauses (builderClauses gates clause))) :
    e.outcome ρ = ScalarTranslation.outcome (evalSequence gates inputs) cTraps compiled := by
  have ⟨hv, ht⟩ := e.read_sound ρ none (by simp)
  rw [pin] at hv ht
  have hc := (bits r.claim (by simp)).trans (fires_of_value hv)
  have hts : (r.traps.map project).any (fun b => b.eval (evalSequence gates inputs)) =
      r.traps.any (fires ρ) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, Function.comp_apply]
    constructor <;> rintro ⟨t, mem, val⟩
    · exact ⟨t, mem, (bits t (by simp [mem])) ▸ val⟩
    · exact ⟨t, mem, (bits t (by simp [mem])).symm ▸ val⟩
  rw [← ScalarTranslation.checked_outcomes trace encoded discharged inputs]
  simp [Claim.outcome, ScalarTranslation.outcome, hts, ht, active, hc]

end Oak.ScalarSourceTerms
