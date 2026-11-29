import Oak.Stdlib.CrdtExtracted
import Oak.Stdlib.CrdtLattice

/-!
# Oak.Stdlib.CrdtBoundedLaws — the bounded (escrow) counter of the `crdt` package

The Bounded Counter of Balegas, Serra, Duarte, Ferreira, Shapiro, Najafzadeh
and Preguiça, "Extending Eventually Consistent Cloud Services with Numeric
Invariants" (SRDS 2015), section III-B, figure 2, with the bound `K = 0`:
`bcounter_*` in `stdlib/crdt.oak`.

Two levels, kept apart.

**Hand model** (namespace `Bounded`; it mentions no extracted code). A state
is a rights matrix `R` and a consumed vector `U` over the naturals, indexed
by naturals, with the actor count `n` a parameter of the sums. Proved:

* `Bounded.lattice`: the pointwise maximum is a `Semilattice`, so
  `Bounded.converges` is strong eventual consistency;
* `inc_inflationary`, `dec_inflationary`, `transfer_inflationary`;
* the invariant `Valid n s` — no actor has given away and consumed more than
  it created and received, that is, every local right is non-negative over
  the naturals: `valid_bottom`, `valid_inc`, `valid_dec` and `valid_transfer`
  under the guards of figure 2, and `valid_join` for two valid states that
  are row-consistent (for each actor, one state's copy of that actor's row
  and consumed word is pointwise below the other's — what single-writer
  rows give; that replicas' states are row-consistent is checked by TLC in
  `spec/tla/crdt/AEBCounter.tla`, not proved here);
* `valid_value`: a valid state has consumed at most what was created, so
  the value is not negative;
* `transfer_conserves`, `inc_created`, `dec_consumed`: the effect of each
  mutator on the value.

The relation of this model to the Oak loops is the differential test
`TestE2EStdlibCrdtBCounter` (compiled package against a Go model of these
definitions), not a theorem.

**Over the extraction** (`Oak/Stdlib/CrdtExtracted.lean`): the failure
frames `bcounter_inc_failure_frame`, `bcounter_dec_failure_frame` and
`bcounter_transfer_failure_frame` — a call that reports an error returns
the state unchanged, for every input and every fuel.
-/

namespace Oak.Stdlib.Crdt

namespace Bounded

/-! ## Finite sums -/

/-- The sum of `f 0, …, f (n - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_le {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k ≤ g k) : sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    simp only [sumTo]; omega

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    simp only [sumTo]; omega

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; omega

theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun k => f k + g k) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; omega

/-- Sums over two indices commute. -/
theorem sumTo_comm (n m : Nat) (f : Nat → Nat → Nat) :
    sumTo n (fun i => sumTo m (fun j => f i j)) = sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero => exact (sumTo_zero m).symm
  | succ n ih =>
    simp only [sumTo]
    rw [ih]
    exact (sumTo_add m (fun j => sumTo n (fun i => f i j)) (fun j => f n j)).symm

/-- Adding `a` at one index adds `a` to the sum when the index is in range. -/
theorem sumTo_update (n j a : Nat) (f : Nat → Nat) :
    sumTo n (fun k => if k = j then f k + a else f k) = sumTo n f + (if j < n then a else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih]
    (repeat' split) <;> omega

/-- A sum is one of its terms plus the sum of the others. -/
theorem sumTo_split {n j : Nat} (hj : j < n) (f : Nat → Nat) :
    sumTo n f = f j + sumTo n (fun k => if k = j then 0 else f k) := by
  have h : sumTo n (fun k => if k = j then (if k = j then 0 else f k) + f j else (if k = j then 0 else f k)) =
      sumTo n (fun k => if k = j then 0 else f k) + (if j < n then f j else 0) :=
    sumTo_update n j (f j) _
  rw [if_pos hj] at h
  have hc : sumTo n f =
      sumTo n (fun k => if k = j then (if k = j then 0 else f k) + f j else (if k = j then 0 else f k)) :=
    sumTo_congr (fun k _ => by
      show f k = if k = j then (if k = j then 0 else f k) + f j else (if k = j then 0 else f k)
      by_cases hk : k = j
      · rw [if_pos hk, if_pos hk, hk]; omega
      · rw [if_neg hk, if_neg hk])
  rw [hc, h, Nat.add_comm]

/-! ## The model -/

/-- A bounded counter: the rights matrix `R` (`R i i` the rights actor `i`
created, `R i j` the rights `i` transferred to `j`) and the vector `U` of
rights consumed. -/
abbrev State : Type := (Nat → Nat → Nat) × (Nat → Nat)

/-- The initial state. -/
def bottom : State := (fun _ _ => 0, fun _ => 0)

/-- Merge: the pointwise maximum of `R` and of `U` (figure 2, `merge`). -/
def lattice : Semilattice State :=
  Semilattice.prod (Semilattice.pi Nat (Semilattice.pi Nat Semilattice.natMax))
    (Semilattice.pi Nat Semilattice.natMax)

theorem join_R (s t : State) (i j : Nat) : (lattice.join s t).1 i j = max (s.1 i j) (t.1 i j) := rfl

theorem join_U (s t : State) (i : Nat) : (lattice.join s t).2 i = max (s.2 i) (t.2 i) := rfl

/-- The order of the lattice is the pointwise order. -/
theorem le_iff (s t : State) :
    lattice.le s t ↔ (∀ i j, s.1 i j ≤ t.1 i j) ∧ ∀ i, s.2 i ≤ t.2 i := by
  simp only [lattice, Semilattice.prod_le, Semilattice.pi_le, Semilattice.natMax_le]

/-- **Strong eventual consistency** for the bounded counter model. -/
theorem converges (s : State) (first second : List State) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    lattice.apply s first = lattice.apply s second :=
  lattice.converges s first second same

/-- `f` with `a` added at `(i, j)`. -/
def bump (f : Nat → Nat → Nat) (i j a : Nat) : Nat → Nat → Nat :=
  fun x y => if x = i ∧ y = j then f x y + a else f x y

theorem bump_ge (f : Nat → Nat → Nat) (i j a x y : Nat) : f x y ≤ bump f i j a x y := by
  simp only [bump]; split <;> omega

theorem bump_of_ne_row {f : Nat → Nat → Nat} {i j a x y : Nat} (h : x ≠ i) : bump f i j a x y = f x y := by
  simp only [bump]; exact if_neg (fun h' => h h'.1)

/-- `increment`: actor `i` creates `a` rights. -/
def inc (s : State) (i a : Nat) : State := (bump s.1 i i a, s.2)

/-- `decrement`: actor `i` consumes `a` rights. -/
def dec (s : State) (i a : Nat) : State := (s.1, fun x => if x = i then s.2 x + a else s.2 x)

/-- `transfer`: actor `i` gives `a` rights to actor `j`. -/
def transfer (s : State) (i j a : Nat) : State := (bump s.1 i j a, s.2)

/-! ## Mutators are inflationary -/

theorem inc_inflationary (s : State) (i a : Nat) : lattice.le s (inc s i a) :=
  (le_iff _ _).mpr ⟨fun x y => bump_ge s.1 i i a x y, fun _ => Nat.le_refl _⟩

theorem dec_inflationary (s : State) (i a : Nat) : lattice.le s (dec s i a) :=
  (le_iff _ _).mpr ⟨fun _ _ => Nat.le_refl _, fun x => by
    show s.2 x ≤ if x = i then s.2 x + a else s.2 x
    split <;> omega⟩

theorem transfer_inflationary (s : State) (i j a : Nat) : lattice.le s (transfer s i j a) :=
  (le_iff _ _).mpr ⟨fun x y => bump_ge s.1 i j a x y, fun _ => Nat.le_refl _⟩

/-! ## The invariant -/

/-- The rights actor `i` holds before spending: created and received. -/
def held (n : Nat) (s : State) (i : Nat) : Nat := sumTo n (fun j => s.1 j i)

/-- The rights actor `i` transferred to others. -/
def given (n : Nat) (s : State) (i : Nat) : Nat := sumTo n (fun j => if j = i then 0 else s.1 i j)

/-- `localRights` of figure 2 (truncated subtraction; exact under `Valid`). -/
def localRights (n : Nat) (s : State) (i : Nat) : Nat := held n s i - (given n s i + s.2 i)

/-- The rights created and the rights consumed, over all actors. -/
def created (n : Nat) (s : State) : Nat := sumTo n (fun i => s.1 i i)

def consumed (n : Nat) (s : State) : Nat := sumTo n (fun i => s.2 i)

/-- `value` of figure 2 with `K = 0` (truncated subtraction; exact under
`Valid`, by `valid_value`). -/
def value (n : Nat) (s : State) : Nat := created n s - consumed n s

/-- **The invariant**: no actor has given away and consumed more than it
created and received. -/
def Valid (n : Nat) (s : State) : Prop := ∀ i, i < n → given n s i + s.2 i ≤ held n s i

theorem valid_bottom (n : Nat) : Valid n bottom := by
  intro i _
  have hg : given n bottom i = 0 :=
    (sumTo_congr (fun k _ => by
      show (if k = i then 0 else 0) = 0
      split <;> rfl)).trans (sumTo_zero n)
  have hu : bottom.2 i = 0 := rfl
  omega

theorem valid_inc {n : Nat} {s : State} (h : Valid n s) (i a : Nat) : Valid n (inc s i a) := by
  intro k hk
  have hg : given n (inc s i a) k = given n s k := sumTo_congr (fun j _ => by
    show (if j = k then 0 else bump s.1 i i a k j) = (if j = k then 0 else s.1 k j)
    simp only [bump]
    (repeat' split) <;> omega)
  have hh : held n s k ≤ held n (inc s i a) k := sumTo_le (fun j _ => bump_ge s.1 i i a j k)
  have hv := h k hk
  show given n (inc s i a) k + s.2 k ≤ held n (inc s i a) k
  omega

/-- A decrement within the local rights preserves the invariant. -/
theorem valid_dec {n : Nat} {s : State} (h : Valid n s) (i a : Nat) (ha : a ≤ localRights n s i) :
    Valid n (dec s i a) := by
  intro k hk
  have hv := h k hk
  have hg : given n (dec s i a) k = given n s k := rfl
  have hh : held n (dec s i a) k = held n s k := rfl
  have hu : (dec s i a).2 k = if k = i then s.2 k + a else s.2 k := rfl
  rw [hg, hh, hu]
  unfold localRights at ha
  split
  · next hki => rw [hki] at hv ⊢; omega
  · exact hv

/-- A transfer within the local rights preserves the invariant. -/
theorem valid_transfer {n : Nat} {s : State} (h : Valid n s) (i j a : Nat) (hj : j < n) (hij : i ≠ j)
    (ha : a ≤ localRights n s i) : Valid n (transfer s i j a) := by
  intro k hk
  have hv := h k hk
  have hh : held n s k ≤ held n (transfer s i j a) k := sumTo_le (fun x _ => bump_ge s.1 i j a x k)
  show given n (transfer s i j a) k + s.2 k ≤ held n (transfer s i j a) k
  by_cases hki : k = i
  · have hu : sumTo n (fun y => if y = j then (if y = k then 0 else s.1 k y) + a else (if y = k then 0 else s.1 k y)) =
        sumTo n (fun y => if y = k then 0 else s.1 k y) + (if j < n then a else 0) :=
      sumTo_update n j a _
    rw [if_pos hj] at hu
    have hg : given n (transfer s i j a) k = given n s k + a := by
      refine Eq.trans ?_ hu
      exact sumTo_congr (fun y _ => by
        show (if y = k then 0 else bump s.1 i j a k y) =
          (if y = j then (if y = k then 0 else s.1 k y) + a else (if y = k then 0 else s.1 k y))
        simp only [bump]
        (repeat' split) <;> omega)
    unfold localRights at ha
    rw [← hki] at ha
    omega
  · have hg : given n (transfer s i j a) k = given n s k := sumTo_congr (fun y _ => by
      show (if y = k then 0 else bump s.1 i j a k y) = (if y = k then 0 else s.1 k y)
      rw [bump_of_ne_row hki])
    omega

/-- One actor's part of `valid_join`: when the left state's copy of the
actor's row and consumed word is below the right state's, the merge keeps
the right state's spending and holds at least the right state's rights. -/
theorem join_valid_at {n : Nat} {s t : State} {i : Nat} (ht : given n t i + t.2 i ≤ held n t i)
    (hrow : ∀ j, j < n → s.1 i j ≤ t.1 i j) (hu : s.2 i ≤ t.2 i) :
    given n (lattice.join s t) i + (lattice.join s t).2 i ≤ held n (lattice.join s t) i := by
  have hg : given n (lattice.join s t) i = given n t i := sumTo_congr (fun j hj => by
    show (if j = i then 0 else max (s.1 i j) (t.1 i j)) = (if j = i then 0 else t.1 i j)
    rw [Nat.max_eq_right (hrow j hj)])
  have hh : held n t i ≤ held n (lattice.join s t) i := sumTo_le (fun j _ => by
    show t.1 j i ≤ max (s.1 j i) (t.1 j i)
    exact Nat.le_max_right _ _)
  have hU : (lattice.join s t).2 i = t.2 i := by rw [join_U]; exact Nat.max_eq_right hu
  rw [hg, hU]; omega

/-- Two states are row-consistent when, for each actor, one state's copy of
that actor's row and consumed word is pointwise below the other's. Rows
written by one actor only, and only growing, are always related this way. -/
def RowConsistent (n : Nat) (s t : State) : Prop :=
  ∀ i, i < n →
    ((∀ j, j < n → s.1 i j ≤ t.1 i j) ∧ s.2 i ≤ t.2 i) ∨ ((∀ j, j < n → t.1 i j ≤ s.1 i j) ∧ t.2 i ≤ s.2 i)

/-- **Merge preserves the invariant** for row-consistent valid states. -/
theorem valid_join {n : Nat} {s t : State} (hs : Valid n s) (ht : Valid n t) (hc : RowConsistent n s t) :
    Valid n (lattice.join s t) := by
  intro i hi
  rcases hc i hi with ⟨hrow, hu⟩ | ⟨hrow, hu⟩
  · exact join_valid_at (ht i hi) hrow hu
  · rw [lattice.comm s t]; exact join_valid_at (hs i hi) hrow hu

/-- **A valid state's value is not negative**: the rights consumed are at
most the rights created. -/
theorem valid_value {n : Nat} {s : State} (h : Valid n s) : consumed n s ≤ created n s := by
  have h1 : sumTo n (fun i => given n s i + s.2 i) ≤ sumTo n (fun i => held n s i) := sumTo_le h
  have h2 : sumTo n (fun i => held n s i) = sumTo n (fun j => sumTo n (fun i => s.1 j i)) :=
    sumTo_comm n n (fun i j => s.1 j i)
  have h3 : sumTo n (fun j => sumTo n (fun i => s.1 j i)) = sumTo n (fun j => s.1 j j + given n s j) :=
    sumTo_congr (fun j hj => sumTo_split hj (fun i => s.1 j i))
  have h4 : sumTo n (fun j => s.1 j j + given n s j) =
      sumTo n (fun j => s.1 j j) + sumTo n (fun j => given n s j) := sumTo_add n _ _
  have h5 : sumTo n (fun i => given n s i + s.2 i) =
      sumTo n (fun i => given n s i) + sumTo n (fun i => s.2 i) := sumTo_add n _ _
  unfold consumed created
  omega

/-! ## The value under each mutator -/

/-- **A transfer conserves the value.** -/
theorem transfer_conserves (n : Nat) (s : State) (i j a : Nat) (hij : i ≠ j) :
    value n (transfer s i j a) = value n s := by
  have hc : created n (transfer s i j a) = created n s := sumTo_congr (fun k _ => by
    show bump s.1 i j a k k = s.1 k k
    simp only [bump]
    exact if_neg (by omega))
  have hu : consumed n (transfer s i j a) = consumed n s := rfl
  unfold value
  rw [hc, hu]

/-- An increment by an actor in range creates exactly its amount. -/
theorem inc_created (n : Nat) (s : State) (i a : Nat) (hi : i < n) :
    created n (inc s i a) = created n s + a ∧ consumed n (inc s i a) = consumed n s := by
  refine ⟨?_, rfl⟩
  have hu : sumTo n (fun k => if k = i then s.1 k k + a else s.1 k k) =
      sumTo n (fun k => s.1 k k) + (if i < n then a else 0) := sumTo_update n i a _
  rw [if_pos hi] at hu
  unfold created
  rw [← hu]
  exact sumTo_congr (fun k _ => by
    show bump s.1 i i a k k = if k = i then s.1 k k + a else s.1 k k
    simp only [bump]
    (repeat' split) <;> omega)

/-- A decrement by an actor in range consumes exactly its amount. -/
theorem dec_consumed (n : Nat) (s : State) (i a : Nat) (hi : i < n) :
    consumed n (dec s i a) = consumed n s + a ∧ created n (dec s i a) = created n s := by
  refine ⟨?_, rfl⟩
  have hu : sumTo n (fun k => if k = i then s.2 k + a else s.2 k) =
      sumTo n (fun k => s.2 k) + (if i < n then a else 0) := sumTo_update n i a _
  rw [if_pos hi] at hu
  exact hu

end Bounded

/-! ## Failure frames of the extracted mutators

Theorems about `Oak/Stdlib/CrdtExtracted.lean`, for every input and every
fuel: no size or range hypothesis. -/

/-- A failed `gcounter_inc` returns the state unchanged. -/
theorem gcounter_inc_failure_frame (state out : Array UInt64) (actor : UInt32) (amount : UInt64)
    (fuel : Nat) (e : Error) (h : gcounter_inc state actor amount fuel = some (.Err e, out)) :
    out = state := by
  unfold gcounter_inc at h
  split at h
  · simp at h; exact h.2.symm
  · split at h
    · simp at h; exact h.2.symm
    · simp at h

/-- Reading the local rights returns the state it was given. -/
theorem bcounter_rights_span_frame (state out : Array UInt64) (n actor : UInt32) (fuel : Nat)
    (r : Result_u64_Error) (h : bcounter_rights_span state n actor fuel = some (r, out)) :
    out = state := by
  unfold bcounter_rights_span at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  simp at h
  exact h.2.symm

/-- **A failed `bcounter_inc` leaves the state unchanged.** -/
theorem bcounter_inc_failure_frame (state out : Array UInt64) (actor : UInt32) (amount : UInt64)
    (fuel : Nat) (e : Error) (h : bcounter_inc state actor amount fuel = some (.Err e, out)) :
    out = state := by
  unfold bcounter_inc at h
  cases hs : bcounter_shape state.size.toUInt32 fuel with
  | none => simp [hs] at h
  | some shape =>
    cases shape with
    | Err e' => simp [hs] at h; exact h.2.symm
    | Ok n =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp at h; exact h.2.symm
      · cases hg : gcounter_inc state (actor * n + actor) amount fuel with
        | none => simp [hg] at h
        | some p =>
          simp [hg] at h
          exact gcounter_inc_failure_frame state out _ amount fuel e (by rw [hg, ← h.1, ← h.2])

/-- **A failed `bcounter_dec` leaves the state unchanged**: a decrement
beyond the local rights (`Insufficient`), like every other error, stores
nothing. -/
theorem bcounter_dec_failure_frame (state out : Array UInt64) (actor : UInt32) (amount : UInt64)
    (fuel : Nat) (e : Error) (h : bcounter_dec state actor amount fuel = some (.Err e, out)) :
    out = state := by
  unfold bcounter_dec at h
  cases hs : bcounter_shape state.size.toUInt32 fuel with
  | none => simp [hs] at h
  | some shape =>
    cases shape with
    | Err e' => simp [hs] at h; exact h.2.symm
    | Ok n =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp at h; exact h.2.symm
      · cases hr : bcounter_rights_span state n actor fuel with
        | none => simp [hr] at h
        | some q =>
          obtain ⟨rights, mid⟩ := q
          have hmid := bcounter_rights_span_frame state mid n actor fuel rights hr
          subst hmid
          cases rights with
          | Err e' => simp [hr] at h; exact h.2.symm
          | Ok rights =>
            simp only [hr, Option.bind_some] at h
            split at h
            · simp at h; exact h.2.symm
            · cases hg : gcounter_inc mid (n * n + actor) amount fuel with
              | none => simp [hg] at h
              | some p =>
                simp [hg] at h
                exact gcounter_inc_failure_frame mid out _ amount fuel e (by rw [hg, ← h.1, ← h.2])

/-- **A failed `bcounter_transfer` leaves the state unchanged.** -/
theorem bcounter_transfer_failure_frame (state out : Array UInt64) (sender receiver : UInt32)
    (amount : UInt64) (fuel : Nat) (e : Error)
    (h : bcounter_transfer state sender receiver amount fuel = some (.Err e, out)) : out = state := by
  unfold bcounter_transfer at h
  cases hs : bcounter_shape state.size.toUInt32 fuel with
  | none => simp [hs] at h
  | some shape =>
    cases shape with
    | Err e' => simp [hs] at h; exact h.2.symm
    | Ok n =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp at h; exact h.2.symm
      · split at h
        · simp at h; exact h.2.symm
        · cases hr : bcounter_rights_span state n sender fuel with
          | none => simp [hr] at h
          | some q =>
            obtain ⟨rights, mid⟩ := q
            have hmid := bcounter_rights_span_frame state mid n sender fuel rights hr
            subst hmid
            cases rights with
            | Err e' => simp [hr] at h; exact h.2.symm
            | Ok rights =>
              simp only [hr, Option.bind_some] at h
              split at h
              · simp at h; exact h.2.symm
              · cases hg : gcounter_inc mid (sender * n + receiver) amount fuel with
                | none => simp [hg] at h
                | some p =>
                  simp [hg] at h
                  exact gcounter_inc_failure_frame mid out _ amount fuel e (by rw [hg, ← h.1, ← h.2])

end Oak.Stdlib.Crdt
