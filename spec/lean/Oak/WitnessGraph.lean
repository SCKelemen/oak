import Std

/-! A scalar witness row keeps five literal words and three slots. Depending
on the kind, each slot is either literal data or the index of a prior term.
The compiled Oak graph test checks this relation on actual normalized rows. -/

namespace Oak.WitnessGraph

abbrev Slot (α : Type) := Sum UInt32 α

structure Row (α : Type) where
  kind : UInt32
  op : UInt32
  width : UInt32
  a : Slot α
  b : Slot α
  c : Slot α
  lo : UInt32
  hi : UInt32
  deriving DecidableEq

def Row.rename (r : Row α) (f : α → β) : Row β :=
  ⟨r.kind, r.op, r.width, r.a.map id f, r.b.map id f, r.c.map id f, r.lo, r.hi⟩

def Row.mentions (r : Row α) (x : α) : Prop :=
  r.a = .inr x ∨ r.b = .inr x ∨ r.c = .inr x

private theorem slot_eq (s : Slot α) (f g : α → β)
    (h : ∀ x, s = .inr x → f x = g x) :
    s.map id f = s.map id g := by
  cases s with
  | inl v => rfl
  | inr x => simp [h x rfl]

private theorem rename_eq (r : Row α) (f g : α → β)
    (h : ∀ x, r.mentions x → f x = g x) : r.rename f = r.rename g := by
  unfold Row.rename
  rw [slot_eq r.a f g (fun x hx => h x (Or.inl hx)),
      slot_eq r.b f g (fun x hx => h x (Or.inr (Or.inl hx))),
      slot_eq r.c f g (fun x hx => h x (Or.inr (Or.inr hx)))]

private theorem rename_twice (r : Row α) (f : α → β) (g : β → γ) :
    (r.rename f).rename g = r.rename (g ∘ f) := by
  rcases r with ⟨k, o, w, a, b, c, lo, hi⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- Validating the eight-word row relation suffices for *any* interpretation
of the scalar nodes at a fixed leaf valuation. The result domain may include
the output width along with its value (as required by signed comparisons).
Neither completeness of hash interning nor injectivity of the map is needed. -/
theorem value_preserved {V : Type} (eval : Row V → V) (size : Nat)
    (source target : Nat → Row Nat) (loc : Nat → Nat) (old new : Nat → V)
    (backward : ∀ i < size, ∀ j, (source i).mentions j → j < i)
    (same : ∀ i < size, target (loc i) = (source i).rename loc)
    (oldStep : ∀ i < size, old i = eval ((source i).rename old))
    (newStep : ∀ i < size, new (loc i) = eval ((target (loc i)).rename new)) :
    ∀ i < size, old i = new (loc i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro bound
    rw [oldStep i bound, newStep i bound, same i bound, rename_twice]
    apply congrArg eval
    apply rename_eq
    intro j member
    have earlier := backward i bound j member
    exact ih j earlier (Nat.lt_trans earlier bound)

/-- Keeping trap roots in order and the final claim last preserves every
observed root, including repetitions, for the current witness input. -/
theorem roots_preserved (roots : List Nat) (size : Nat) (loc : Nat → Nat)
    (old new : Nat → V) (valid : ∀ i ∈ roots, i < size)
    (equal : ∀ i < size, old i = new (loc i)) :
    roots.map old = (roots.map loc).map new := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact equal i (valid i hi)

end Oak.WitnessGraph
