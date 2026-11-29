import Oak.Escape

namespace Oak.ReturnedMatchBorrow

/-! Lexical provenance for the returned-borrow fragment. Owner IDs distinguish even
parameters at the same scope depth. A borrowed descriptor retains its owner through
aliases and pattern bindings. Slicing an owned copy takes its local storage owner. A choice
models alternatives conservatively, independently of its guard. -/

inductive Expr where
  | borrow (owner : Nat)
  | sliceCopy
  | use (name : Nat)
  | bind (name : Nat) (source body : Expr)
  | choice (left right : Expr)
  deriving Repr

abbrev Env (α : Type) := Nat → Option α

def extend (env : Env α) (name : Nat) (v : α) : Env α :=
  fun n => if n = name then some v else env n

/-- Evaluation selects one arm and uses only that arm's lexical environment. -/
inductive Eval (localOwner : Nat) : Env Nat → Expr → Nat → Prop where
  | borrow : Eval localOwner env (.borrow o) o
  | sliceCopy : Eval localOwner env .sliceCopy localOwner
  | use : env name = some o → Eval localOwner env (.use name) o
  | bind : Eval localOwner env src o → Eval localOwner (extend env name o) body result →
      Eval localOwner env (.bind name src body) result
  | left : Eval localOwner env a o → Eval localOwner env (.choice a b) o
  | right : Eval localOwner env b o → Eval localOwner env (.choice a b) o

def origins (localOwner : Nat) (env : Env (List Nat)) : Expr → Option (List Nat)
  | .borrow o => some [o]
  | .sliceCopy => some [localOwner]
  | .use n => env n
  | .bind n src body => do
    let os ← origins localOwner env src
    origins localOwner (extend env n os) body
  | .choice a b => do
    let as ← origins localOwner env a
    let bs ← origins localOwner env b
    pure (as ++ bs)

def Covers (env : Env Nat) (known : Env (List Nat)) : Prop :=
  ∀ n o os, env n = some o → known n = some os → o ∈ os

private theorem extend_covers (h : Covers env known) (mem : o ∈ os) :
    Covers (extend env n o) (extend known n os) := by
  intro m x xs hx hxs
  by_cases eq : m = n
  · subst m
    simp [extend] at hx hxs
    simpa [← hx, ← hxs] using mem
  · exact h m x xs (by simpa [extend, eq] using hx) (by simpa [extend, eq] using hxs)

/-- A successful trace includes the origin of every evaluation. The proof
allows nested shadowing and identical binder names in distinct arms. -/
theorem eval_origin {env : Env Nat} (he : Eval localOwner env expr o)
    (hc : Covers env known) (ht : origins localOwner known expr = some os) : o ∈ os := by
  induction he generalizing known os with
  | borrow | sliceCopy =>
    simp [origins] at ht
    subst os
    simp
  | use h => exact hc _ _ _ h ht
  | bind _ _ isrc ibody =>
    obtain ⟨_, hs, hb⟩ := Option.bind_eq_some_iff.mp ht
    exact ibody (extend_covers hc (isrc hc hs)) hb
  | left _ ih | right _ ih =>
    obtain ⟨as, ha, rest⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨bs, hb, eq⟩ := Option.bind_eq_some_iff.mp rest
    have equal : as ++ bs = os := Option.some.inj eq
    subst os
    first | exact List.mem_append_left _ (ih hc ha) | exact List.mem_append_right _ (ih hc hb)

/-- The return contract lists the backing owners the signature permits. -/
def admit (localOwner : Nat) (known : Env (List Nat)) (allowed : List Nat) (expr : Expr) : Bool :=
  match origins localOwner known expr with
  | none => false
  | some os => os.all fun o => decide (o ∈ allowed)

theorem admitted_owner (he : Eval localOwner env expr o) (hc : Covers env known)
    (ha : admit localOwner known allowed expr = true) : o ∈ allowed := by
  unfold admit at ha
  cases ht : origins localOwner known expr with
  | none => simp [ht] at ha
  | some os =>
    simp only [ht, List.all_eq_true, decide_eq_true_eq] at ha
    exact ha o (eval_origin he hc ht)

/-- Permitted owners outlive the callee. Returning the selected descriptor
preserves the escape model's live-loan invariant. -/
theorem accepted_return_wf (s : Oak.Escape.State) (depthOf : Nat → Nat) (hwf : Oak.Escape.WF s)
    (he : Eval localOwner env expr o) (hc : Covers env known)
    (ha : admit localOwner known allowed expr = true)
    (lives : ∀ id ∈ allowed, depthOf id < s.depth) :
    Oak.Escape.WF (Oak.Escape.escape s ⟨depthOf o, s.depth⟩) :=
  Oak.Escape.escape_outer_owner_preserves_wf hwf (lives o (admitted_owner he hc ha))

/-! The live checker also has to keep a shadowed descriptor's loan active
while using its visible name for the arm binding. These facts describe
renaming the descriptor keys and the references between them. -/

structure LiveLoan where
  name : Nat
  owner : Nat
  parent : Option Nat
  children : List Nat
  deriving DecidableEq

def renameLoan (f : Nat → Nat) (loan : LiveLoan) : LiveLoan :=
  { loan with name := f loan.name, parent := loan.parent.map f, children := loan.children.map f }

/-- Every backing owner is still present while its descriptor is hidden. -/
theorem rename_owners (loans : List LiveLoan) (f : Nat → Nat) :
    (loans.map (renameLoan f)).map LiveLoan.owner = loans.map LiveLoan.owner := by
  simp [List.map_map, Function.comp_def, renameLoan]

/-- A parent's suspension still names the same child under fresh keys. -/
theorem rename_child (loan : LiveLoan) (f : Nat → Nat)
    (inj : ∀ x y, f x = f y → x = y) :
    f child ∈ (renameLoan f loan).children ↔ child ∈ loan.children := by
  simp only [renameLoan, List.mem_map]
  exact ⟨fun ⟨x, mem, eq⟩ => inj x child eq ▸ mem, fun mem => ⟨child, mem, rfl⟩⟩

/-- Restoring keys after dropping the arm's own loans recovers every entry
and both directions of its reborrow edges. -/
theorem restore_renamed_loans (loans : List LiveLoan) (f undo : Nat → Nat)
    (inv : ∀ n, undo (f n) = n) :
    (loans.map (renameLoan f)).map (renameLoan undo) = loans := by
  have restore (loan : LiveLoan) : renameLoan undo (renameLoan f loan) = loan := by
    cases loan with
    | mk name owner parent children =>
      cases parent <;> simp [renameLoan, List.map_map, Function.comp_def, inv]
  induction loans with
  | nil => rfl
  | cons _ _ ih => simp [restore, ih]

end Oak.ReturnedMatchBorrow
