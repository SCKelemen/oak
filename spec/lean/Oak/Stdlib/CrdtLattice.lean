/-!
# Oak.Stdlib.CrdtLattice — join-semilattices and strong eventual consistency

The mathematical core shared by every type of the `crdt` package
(`stdlib/crdt.oak`), following Shapiro, Preguiça, Baquero and Zawirski,
"A comprehensive study of Convergent and Commutative Replicated Data Types"
(2011), section 2.3 and proposition 2.1, and the proof structure of Gomes,
Kleppmann, Mulligan and Beresford, "Verifying Strong Eventual Consistency
in Distributed Systems" (2017): convergence is proved once, abstractly, for
any merge that is commutative, associative and idempotent, and each data
type then only has to show that its merge is one.

A state-based replica's state is the join of the updates it has received: a
local mutation is the join with its delta (Almeida, Shoker, Baquero 2018,
section 4) and a received state or delta is joined in. `converges` is the
strong eventual consistency statement: two replicas that have received the
same *set* of updates, in any order and with any duplication, hold equal
states.

This file is a hand-written model; it mentions no extracted code. The
type-specific files instantiate `Semilattice` with the merges the
extraction computes or with models of them.
-/

namespace Oak.Stdlib.Crdt

/-- A join-semilattice, presented by its merge. -/
structure Semilattice (α : Type) where
  join : α → α → α
  comm : ∀ a b, join a b = join b a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  idem : ∀ a, join a a = a

namespace Semilattice

variable {α : Type} (L : Semilattice α)

/-- The order of the lattice: `a ≤ b` when merging `a` into `b` changes
nothing. -/
def le (a b : α) : Prop := L.join a b = b

theorem le_refl (a : α) : L.le a a := L.idem a

theorem le_antisymm {a b : α} (hab : L.le a b) (hba : L.le b a) : a = b := by
  unfold le at hab hba
  rw [← hba, L.comm, hab]

theorem le_trans {a b c : α} (hab : L.le a b) (hbc : L.le b c) : L.le a c := by
  unfold le at *
  rw [← hbc, ← L.assoc, hab]

/-- Merge is inflationary in both arguments. -/
theorem le_join_left (a b : α) : L.le a (L.join a b) := by
  unfold le; rw [← L.assoc, L.idem]

theorem le_join_right (a b : α) : L.le b (L.join a b) := by
  rw [L.comm]; exact L.le_join_left b a

/-- Merge is the least upper bound. -/
theorem join_least {a b u : α} (ha : L.le a u) (hb : L.le b u) : L.le (L.join a b) u := by
  unfold le at *
  rw [L.assoc, hb, ha]

/-- Merge is monotone. -/
theorem join_mono {a b c d : α} (hac : L.le a c) (hbd : L.le b d) : L.le (L.join a b) (L.join c d) :=
  L.join_least (L.le_trans hac (L.le_join_left c d)) (L.le_trans hbd (L.le_join_right c d))

/-- The state of a replica that starts at `s` and merges the updates of
`updates` in order. -/
def apply (s : α) (updates : List α) : α := updates.foldl L.join s

/-- Applying updates is inflationary: the state never moves down. -/
theorem apply_ge_init (s : α) (updates : List α) : L.le s (L.apply s updates) := by
  induction updates generalizing s with
  | nil => exact L.le_refl s
  | cons x rest ih => exact L.le_trans (L.le_join_left s x) (ih (L.join s x))

/-- Every applied update is included in the state. -/
theorem apply_ge_mem {s x : α} {updates : List α} (hx : x ∈ updates) : L.le x (L.apply s updates) := by
  induction updates generalizing s with
  | nil => cases hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst h; exact L.le_trans (L.le_join_right s x) (L.apply_ge_init (L.join s x) rest)
    · exact ih h

/-- The state is the least upper bound of the initial state and the applied
updates. -/
theorem apply_least {s u : α} {updates : List α} (hs : L.le s u) (hall : ∀ x ∈ updates, L.le x u) :
    L.le (L.apply s updates) u := by
  induction updates generalizing s with
  | nil => exact hs
  | cons y rest ih =>
    exact ih (L.join_least hs (hall y (List.mem_cons_self))) (fun x hx => hall x (List.mem_cons_of_mem y hx))

/-- **Strong eventual consistency.** Two replicas that start from the same
state and have applied the same set of updates — in any order, each any
number of times — hold equal states. -/
theorem converges (s : α) (first second : List α) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    L.apply s first = L.apply s second :=
  L.le_antisymm
    (L.apply_least (L.apply_ge_init s second) (fun _ hx => L.apply_ge_mem ((same _).mp hx)))
    (L.apply_least (L.apply_ge_init s first) (fun _ hx => L.apply_ge_mem ((same _).mpr hx)))

/-- Duplicated and reordered deliveries are harmless: re-applying an update
already applied changes nothing. -/
theorem apply_duplicate {s x : α} {updates : List α} (hx : x ∈ updates) :
    L.join (L.apply s updates) x = L.apply s updates := by
  rw [L.comm]; exact L.apply_ge_mem hx

/-- Merging two replicas equals applying the union of their updates. -/
theorem join_apply (s : α) (first second : List α) :
    L.join (L.apply s first) (L.apply s second) = L.apply s (first ++ second) := by
  apply L.le_antisymm
  · apply L.join_least
    · exact L.apply_least (L.apply_ge_init s _) (fun x hx => L.apply_ge_mem (List.mem_append_left _ hx))
    · exact L.apply_least (L.apply_ge_init s _) (fun x hx => L.apply_ge_mem (List.mem_append_right _ hx))
  · apply L.apply_least
    · exact L.le_trans (L.apply_ge_init s first) (L.le_join_left _ _)
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact L.le_trans (L.apply_ge_mem h) (L.le_join_left _ _)
      · exact L.le_trans (L.apply_ge_mem h) (L.le_join_right _ _)

/-! ## Constructions -/

/-- Naturals under maximum. -/
def natMax : Semilattice Nat where
  join := max
  comm := Nat.max_comm
  assoc := Nat.max_assoc
  idem := Nat.max_self

/-- Naturals under minimum. -/
def natMin : Semilattice Nat where
  join := min
  comm := Nat.min_comm
  assoc := Nat.min_assoc
  idem := Nat.min_self

/-- Booleans under disjunction. -/
def boolOr : Semilattice Bool where
  join := (· || ·)
  comm := Bool.or_comm
  assoc := Bool.or_assoc
  idem := Bool.or_self

/-- The product of two semilattices, merged componentwise. -/
def prod {β : Type} (A : Semilattice α) (B : Semilattice β) : Semilattice (α × β) where
  join := fun x y => (A.join x.1 y.1, B.join x.2 y.2)
  comm := fun x y => by simp [A.comm x.1 y.1, B.comm x.2 y.2]
  assoc := fun x y z => by simp [A.assoc, B.assoc]
  idem := fun x => by simp [A.idem, B.idem]

/-- Functions into a semilattice, merged pointwise: maps keyed by actor or
by element. -/
def pi (ι : Type) (A : Semilattice α) : Semilattice (ι → α) where
  join := fun f g i => A.join (f i) (g i)
  comm := fun f g => funext fun i => A.comm (f i) (g i)
  assoc := fun f g h => funext fun i => A.assoc (f i) (g i) (h i)
  idem := fun f => funext fun i => A.idem (f i)

theorem pi_le {ι : Type} (A : Semilattice α) (f g : ι → α) :
    (pi ι A).le f g ↔ ∀ i, A.le (f i) (g i) := by
  constructor
  · intro h i; exact congrFun h i
  · intro h; exact funext h

theorem prod_le {β : Type} (A : Semilattice α) (B : Semilattice β) (x y : α × β) :
    (prod A B).le x y ↔ A.le x.1 y.1 ∧ B.le x.2 y.2 := by
  constructor
  · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · intro h; exact Prod.ext h.1 h.2

theorem natMax_le (a b : Nat) : natMax.le a b ↔ a ≤ b := by
  show max a b = b ↔ a ≤ b
  omega

theorem boolOr_le (a b : Bool) : boolOr.le a b ↔ (a = true → b = true) := by
  show (a || b) = b ↔ _
  cases a <;> cases b <;> simp

end Semilattice

end Oak.Stdlib.Crdt
