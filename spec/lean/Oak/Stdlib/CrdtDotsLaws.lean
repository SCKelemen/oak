import Oak.Stdlib.CrdtLattice

/-!
# Oak.Stdlib.CrdtDotsLaws — the dot store of the `crdt` package, as a model

A hand-written model of the dot store of `stdlib/crdt_dots.oak` — the state
behind the add-wins observed-remove set, the multi-value register and the
flags — following Almeida, Shoker and Baquero, "Delta State Replicated Data
Types" (2018), section 7 (dot stores with a causal context), and Bieniusa
et al., "An optimized conflict-free replicated set" (2012), section 4.
Nothing here mentions the extracted loops. `CrdtMergeRefinement.lean`
proves that the extracted `dots_merge` computes this model's `join`, for
every input, and `CrdtDotsAssignRefinement.lean` that the extracted
`dots_assign` and `dots_clear` compute this model's `assign` and `clear`
and `dots_apply_delta` its `join` with a delta state, and that
`awset_add`, `awset_remove` and `mvreg_write` are this file's `add`,
`remove` and the write of `register_write`.
`compiler/e2e_stdlib_crdt_test.go` runs this file's definitions as a Go
model over generated traces and compares them with the compiled package
after every operation.

A state is a set of entries `(key, dot)` and a causal context, the set of
dots observed. Proved here, for every state:

* `join` is commutative, associative and idempotent (`lattice`), so
  `Semilattice.converges` is strong eventual consistency for the set, the
  register and the flags;
* the mutators are inflationary, and each equals the join of the state with
  its delta (`assign_eq_join_delta`, `clear_eq_join_delta`): shipping the
  delta and merging it is the same as shipping the state;
* add-wins: an add survives the merge with any replica that has not
  observed it, in particular with a concurrent remove (`add_wins`), and a
  remove cancels exactly the adds it had observed (`remove_observed_only`);
* the multi-value register holds exactly the maximal antichain of writes:
  the state reached from a history of writes is the set of writes no other
  write has observed, and `join` and `write` preserve that
  (`register_join`, `register_write`);
* the enable-wins and disable-wins flags are the one-key instances.
-/

namespace Oak.Stdlib.Crdt

/-- A dot `(actor, seq)` names one event. -/
abbrev Dot := Nat × Nat

/-- The dot store: the surviving entries and the dots observed. -/
structure DotStore (κ : Type) where
  entries : κ × Dot → Prop
  ctx : Dot → Prop

namespace DotStore

variable {κ : Type}

theorem ext {a b : DotStore κ} (he : ∀ e, a.entries e ↔ b.entries e) (hc : ∀ d, a.ctx d ↔ b.ctx d) :
    a = b := by
  cases a; cases b
  simp only [mk.injEq]
  exact ⟨funext fun e => propext (he e), funext fun d => propext (hc d)⟩

/-- The empty store. -/
def bottom : DotStore κ := { entries := fun _ => False, ctx := fun _ => False }

/-- Join (Almeida et al. 2018, section 7.2): an entry survives when both
sides hold it, or one side holds it and the other side has not observed its
dot; the contexts are united. This is what `dots_merge` computes. -/
def join (a b : DotStore κ) : DotStore κ where
  entries := fun e => (a.entries e ∧ b.entries e) ∨ (a.entries e ∧ ¬ b.ctx e.2) ∨ (b.entries e ∧ ¬ a.ctx e.2)
  ctx := fun d => a.ctx d ∨ b.ctx d

theorem join_comm (a b : DotStore κ) : join a b = join b a := by
  apply ext <;> intro x <;> simp only [join] <;> grind

theorem join_assoc (a b c : DotStore κ) : join (join a b) c = join a (join b c) := by
  apply ext <;> intro x <;> simp only [join] <;> grind

theorem join_idem (a : DotStore κ) : join a a = a := by
  apply ext <;> intro x <;> simp only [join] <;> grind

/-- **The dot store is a join-semilattice**, for every state. -/
def lattice (κ : Type) : Semilattice (DotStore κ) where
  join := join
  comm := join_comm
  assoc := join_assoc
  idem := join_idem

/-- A state as the package maintains it: every entry's dot has been
observed, and a dot names one event, so it is attached to one key. -/
structure Valid (s : DotStore κ) : Prop where
  observed : ∀ e, s.entries e → s.ctx e.2
  functional : ∀ k₁ k₂ d, s.entries (k₁, d) → s.entries (k₂, d) → k₁ = k₂

theorem join_observed (a b : DotStore κ) (ha : ∀ e, a.entries e → a.ctx e.2)
    (hb : ∀ e, b.entries e → b.ctx e.2) : ∀ e, (join a b).entries e → (join a b).ctx e.2 := by
  intro e h
  simp only [join] at h ⊢
  grind

/-! ## Mutators and their deltas -/

/-- Replace every entry whose key satisfies `drop` by one entry
`(key, dot)` and observe `dot`: the add of the set (`drop` is "equals
key"), the write of the register and the enable of a flag (`drop` is
everything). This is `dots_assign`. -/
def assign (s : DotStore κ) (drop : κ → Prop) (key : κ) (dot : Dot) : DotStore κ where
  entries := fun e => e = (key, dot) ∨ (s.entries e ∧ ¬ drop e.1)
  ctx := fun d => d = dot ∨ s.ctx d

/-- The delta of `assign` (Almeida et al. 2018, section 7.3): the new entry,
with the new dot and the dots of the replaced entries as context. -/
def assignDelta (s : DotStore κ) (drop : κ → Prop) (key : κ) (dot : Dot) : DotStore κ where
  entries := fun e => e = (key, dot)
  ctx := fun d => d = dot ∨ ∃ k, drop k ∧ s.entries (k, d)

/-- Remove every entry whose key satisfies `drop`; the context is
unchanged. This is `dots_clear`: the remove of the set, the disable of an
enable-wins flag. -/
def clear (s : DotStore κ) (drop : κ → Prop) : DotStore κ where
  entries := fun e => s.entries e ∧ ¬ drop e.1
  ctx := s.ctx

/-- The delta of `clear`: no entries, the removed dots as context. -/
def clearDelta (s : DotStore κ) (drop : κ → Prop) : DotStore κ where
  entries := fun _ => False
  ctx := fun d => ∃ k, drop k ∧ s.entries (k, d)

/-- **Delta law for assign.** Merging the delta into the state the mutator
started from gives the mutator's result, for a valid state and a fresh
dot. -/
theorem assign_eq_join_delta (s : DotStore κ) (hs : s.Valid) (drop : κ → Prop) (key : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : join s (assignDelta s drop key dot) = assign s drop key dot := by
  apply ext
  · intro e
    simp only [join, assignDelta, assign]
    constructor
    · rintro (⟨_, h⟩ | ⟨he, hn⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · refine Or.inr ⟨he, fun hd => hn (Or.inr ⟨e.1, hd, he⟩)⟩
      · exact Or.inl h
    · rintro (h | ⟨he, hd⟩)
      · subst h; exact Or.inr (Or.inr ⟨rfl, fresh⟩)
      · refine Or.inr (Or.inl ⟨he, ?_⟩)
        rintro (h | ⟨k, hk, hke⟩)
        · exact fresh (h ▸ hs.observed e he)
        · have : e.1 = k := hs.functional e.1 k e.2 he hke
          exact hd (this ▸ hk)
  · intro d
    simp only [join, assignDelta, assign]
    constructor
    · rintro (h | h | ⟨k, _, hk⟩)
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inr (hs.observed (k, d) hk)
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h

/-- **Delta law for clear.** -/
theorem clear_eq_join_delta (s : DotStore κ) (hs : s.Valid) (drop : κ → Prop) :
    join s (clearDelta s drop) = clear s drop := by
  apply ext
  · intro e
    simp only [join, clearDelta, clear]
    constructor
    · rintro (⟨_, h⟩ | ⟨he, hn⟩ | ⟨h, _⟩)
      · exact absurd h id
      · exact ⟨he, fun hd => hn ⟨e.1, hd, he⟩⟩
      · exact absurd h id
    · rintro ⟨he, hd⟩
      refine Or.inr (Or.inl ⟨he, ?_⟩)
      rintro ⟨k, hk, hke⟩
      have : e.1 = k := hs.functional e.1 k e.2 he hke
      exact hd (this ▸ hk)
  · intro d
    simp only [join, clearDelta, clear]
    constructor
    · rintro (h | ⟨k, _, hk⟩)
      · exact h
      · exact hs.observed (k, d) hk
    · exact Or.inl

/-- The mutators are inflationary in the lattice order. -/
theorem assign_inflationary (s : DotStore κ) (hs : s.Valid) (drop : κ → Prop) (key : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : (lattice κ).le s (assign s drop key dot) := by
  rw [← assign_eq_join_delta s hs drop key dot fresh]
  exact (lattice κ).le_join_left s _

theorem clear_inflationary (s : DotStore κ) (hs : s.Valid) (drop : κ → Prop) :
    (lattice κ).le s (clear s drop) := by
  rw [← clear_eq_join_delta s hs drop]
  exact (lattice κ).le_join_left s _

/-- The mutators keep states valid. -/
theorem assign_valid (s : DotStore κ) (hs : s.Valid) (drop : κ → Prop) (key : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : (assign s drop key dot).Valid where
  observed := by
    rintro e (h | ⟨he, _⟩)
    · exact Or.inl (by rw [h])
    · exact Or.inr (hs.observed e he)
  functional := by
    rintro k₁ k₂ d (h₁ | ⟨h₁, _⟩) (h₂ | ⟨h₂, _⟩)
    · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1]
    · exact absurd (hs.observed _ h₂) ((Prod.mk.inj h₁).2 ▸ fresh)
    · exact absurd (hs.observed _ h₁) ((Prod.mk.inj h₂).2 ▸ fresh)
    · exact hs.functional k₁ k₂ d h₁ h₂

theorem clear_valid (s : DotStore κ) (hs : s.Valid) (drop : κ → Prop) : (clear s drop).Valid where
  observed := fun e h => hs.observed e h.1
  functional := fun k₁ k₂ d h₁ h₂ => hs.functional k₁ k₂ d h₁.1 h₂.1

/-- Merging a set of deltas is merging the states they came from: the join
of two mutated states is the base state joined with both deltas. -/
theorem join_of_deltas (s d₁ d₂ : DotStore κ) :
    join (join s d₁) (join s d₂) = join (join s d₁) d₂ := by
  apply ext <;> intro x <;> simp only [join] <;> grind

/-! ## The observed-remove set -/

/-- The element is in the set: some add of it survives (`awset_contains`). -/
def has (s : DotStore κ) (key : κ) : Prop := ∃ d, s.entries (key, d)

/-- Add and remove of the observed-remove set. -/
def add (s : DotStore κ) (key : κ) (dot : Dot) : DotStore κ := assign s (· = key) key dot

def remove (s : DotStore κ) (key : κ) : DotStore κ := clear s (· = key)

theorem add_has (s : DotStore κ) (key : κ) (dot : Dot) : (add s key dot).has key :=
  ⟨dot, Or.inl rfl⟩

theorem remove_not_has (s : DotStore κ) (key : κ) : ¬ (remove s key).has key := by
  rintro ⟨d, _, h⟩
  exact h rfl

/-- Other elements are untouched by an add or a remove. -/
theorem add_frame (s : DotStore κ) (key other : κ) (dot : Dot) (hne : other ≠ key) : (add s key dot).has other ↔ s.has other := by
  constructor
  · rintro ⟨d, h | ⟨h, _⟩⟩
    · exact absurd (Prod.mk.inj h).1 hne
    · exact ⟨d, h⟩
  · rintro ⟨d, h⟩
    exact ⟨d, Or.inr ⟨h, hne⟩⟩

theorem remove_frame (s : DotStore κ) (key other : κ) (hne : other ≠ key) :
    (remove s key).has other ↔ s.has other := by
  constructor
  · rintro ⟨d, h, _⟩; exact ⟨d, h⟩
  · rintro ⟨d, h⟩; exact ⟨d, h, hne⟩

/-- **Add-wins.** An add survives the merge with any replica that has not
observed its dot. -/
theorem add_survives (a b : DotStore κ) (key : κ) (dot : Dot) (ha : a.entries (key, dot))
    (unseen : ¬ b.ctx dot) : (join a b).has key :=
  ⟨dot, Or.inr (Or.inl ⟨ha, unseen⟩)⟩

/-- **Add-wins over a concurrent remove.** From one state `s`, replica A
adds `key` under a fresh dot while replica B removes `key`; after the merge,
in either order, `key` is in the set. -/
theorem add_wins (s : DotStore κ) (key : κ) (dot : Dot) (fresh : ¬ s.ctx dot) :
    (join (add s key dot) (remove s key)).has key ∧ (join (remove s key) (add s key dot)).has key := by
  have h := add_survives (add s key dot) (remove s key) key dot (Or.inl rfl) fresh
  exact ⟨h, by rw [join_comm]; exact h⟩

/-- **A remove cancels exactly the adds it observed.** After merging any
state `a` with the remove of `key` performed at `s`, the surviving adds of
`key` are those of `a` that `s` had not observed. -/
theorem remove_observed_only (a s : DotStore κ) (key : κ) (d : Dot) :
    (join a (remove s key)).entries (key, d) ↔ a.entries (key, d) ∧ ¬ s.ctx d := by
  simp only [join, remove, clear]
  grind

/-! ## The multi-value register -/

/-- A write event: its dot, its value, and the dots the writer had
observed when it wrote. -/
structure Write (ν : Type) where
  dot : Dot
  value : ν
  seen : Dot → Prop

/-- A history is a set of writes. -/
abbrev History (ν : Type) := Write ν → Prop

/-- The register state a history denotes: the writes that no write of the
history has observed — the maximal antichain of the causal order — with
every write's dot as context. -/
def ofHistory {ν : Type} (h : History ν) : DotStore ν where
  entries := fun e => ∃ w, h w ∧ w.value = e.1 ∧ w.dot = e.2 ∧ ∀ w', h w' → ¬ w'.seen w.dot
  ctx := fun d => ∃ w, h w ∧ w.dot = d

/-- A history of a correct execution: a dot names one write, and a writer
has observed only writes of the history (causal closure). -/
structure Causal {ν : Type} (h : History ν) : Prop where
  unique : ∀ w w', h w → h w' → w.dot = w'.dot → w = w'
  closed : ∀ w d, h w → w.seen d → ∃ w', h w' ∧ w'.dot = d

/-- **Merge keeps exactly the maximal antichain.** The join of the states
of two causally closed histories is the state of their union. -/
theorem register_join {ν : Type} (h₁ h₂ : History ν) (c₁ : Causal h₁) (c₂ : Causal h₂)
    (unique : ∀ w w', (h₁ w ∨ h₂ w) → (h₁ w' ∨ h₂ w') → w.dot = w'.dot → w = w') :
    join (ofHistory h₁) (ofHistory h₂) = ofHistory (fun w => h₁ w ∨ h₂ w) := by
  apply ext
  · intro e
    simp only [join, ofHistory]
    constructor
    · rintro (⟨⟨w, hw, hv, hd, hmax⟩, ⟨w', hw', _, hd', hmax'⟩⟩ | ⟨⟨w, hw, hv, hd, hmax⟩, hn⟩ |
        ⟨⟨w, hw, hv, hd, hmax⟩, hn⟩)
      · have hsame : w = w' := unique w w' (Or.inl hw) (Or.inr hw') (by rw [hd, hd'])
        refine ⟨w, Or.inl hw, hv, hd, ?_⟩
        rintro x (hx | hx)
        · exact hmax x hx
        · rw [hsame]; exact hmax' x hx
      · refine ⟨w, Or.inl hw, hv, hd, ?_⟩
        rintro x (hx | hx)
        · exact hmax x hx
        · intro hseen
          obtain ⟨y, hy, hyd⟩ := c₂.closed x w.dot hx hseen
          exact hn ⟨y, hy, by rw [hyd, hd]⟩
      · refine ⟨w, Or.inr hw, hv, hd, ?_⟩
        rintro x (hx | hx)
        · intro hseen
          obtain ⟨y, hy, hyd⟩ := c₁.closed x w.dot hx hseen
          exact hn ⟨y, hy, by rw [hyd, hd]⟩
        · exact hmax x hx
    · rintro ⟨w, hw | hw, hv, hd, hmax⟩
      · have hin : ∃ w₀, h₁ w₀ ∧ w₀.value = e.1 ∧ w₀.dot = e.2 ∧ ∀ w', h₁ w' → ¬ w'.seen w₀.dot :=
          ⟨w, hw, hv, hd, fun x hx => hmax x (Or.inl hx)⟩
        by_cases hctx : ∃ y, h₂ y ∧ y.dot = e.2
        · obtain ⟨y, hy, hyd⟩ := hctx
          have hsame : y = w := unique y w (Or.inr hy) (Or.inl hw) (by rw [hyd, hd])
          exact Or.inl ⟨hin, ⟨w, hsame ▸ hy, hv, hd, fun x hx => hmax x (Or.inr hx)⟩⟩
        · exact Or.inr (Or.inl ⟨hin, hctx⟩)
      · have hin : ∃ w₀, h₂ w₀ ∧ w₀.value = e.1 ∧ w₀.dot = e.2 ∧ ∀ w', h₂ w' → ¬ w'.seen w₀.dot :=
          ⟨w, hw, hv, hd, fun x hx => hmax x (Or.inr hx)⟩
        by_cases hctx : ∃ y, h₁ y ∧ y.dot = e.2
        · obtain ⟨y, hy, hyd⟩ := hctx
          have hsame : y = w := unique y w (Or.inl hy) (Or.inr hw) (by rw [hyd, hd])
          exact Or.inl ⟨⟨w, hsame ▸ hy, hv, hd, fun x hx => hmax x (Or.inl hx)⟩, hin⟩
        · exact Or.inr (Or.inr ⟨hin, hctx⟩)
  · intro d
    simp only [join, ofHistory]
    constructor
    · rintro (⟨w, hw, hd⟩ | ⟨w, hw, hd⟩)
      · exact ⟨w, Or.inl hw, hd⟩
      · exact ⟨w, Or.inr hw, hd⟩
    · rintro ⟨w, hw | hw, hd⟩
      · exact Or.inl ⟨w, hw, hd⟩
      · exact Or.inr ⟨w, hw, hd⟩

/-- **A write replaces what it has observed.** A write under a fresh dot by
a writer that has observed the whole history leaves exactly that write:
`mvreg_write` (`assign` dropping every entry) is the state of the extended
history. -/
theorem register_write {ν : Type} (h : History ν) (c : Causal h) (w : Write ν)
    (fresh : ¬ (ofHistory h).ctx w.dot) (sees : ∀ d, w.seen d ↔ (ofHistory h).ctx d) :
    assign (ofHistory h) (fun _ => True) w.value w.dot = ofHistory (fun x => h x ∨ x = w) := by
  apply ext
  · intro e
    simp only [assign, ofHistory]
    constructor
    · rintro (he | ⟨_, hn⟩)
      · refine ⟨w, Or.inr rfl, by rw [he], by rw [he], ?_⟩
        rintro x (hx | hx)
        · intro hseen
          exact fresh (c.closed x w.dot hx hseen)
        · rw [hx]; intro hseen; exact fresh ((sees w.dot).mp hseen)
      · exact absurd trivial hn
    · rintro ⟨x, hx | hx, hv, hd, hmax⟩
      · exact absurd ((sees x.dot).mpr ⟨x, hx, rfl⟩) (hmax w (Or.inr rfl))
      · subst hx; exact Or.inl (Prod.ext hv.symm hd.symm)
  · intro d
    simp only [assign, ofHistory]
    constructor
    · rintro (hd | ⟨x, hx, hxd⟩)
      · exact ⟨w, Or.inr rfl, hd.symm⟩
      · exact ⟨x, Or.inl hx, hxd⟩
    · rintro ⟨x, hx | hx, hxd⟩
      · exact Or.inr ⟨x, hx, hxd⟩
      · subst hx; exact Or.inl hxd.symm

/-- After such a write the register holds one sibling: the written value. -/
theorem register_write_single {ν : Type} (s : DotStore ν) (value : ν) (dot : Dot) (e : ν × Dot) :
    (assign s (fun _ => True) value dot).entries e ↔ e = (value, dot) := by
  simp only [assign]
  grind

/-! ## Flags -/

/-- An enable-wins flag is enabled while an enable event survives; a
disable-wins flag is enabled while no disable event survives. Both are dot
stores over the one key `()`. -/
def enabledEW (s : DotStore Unit) : Prop := s.has ()

def enabledDW (s : DotStore Unit) : Prop := ¬ s.has ()

/-- **Enable-wins.** Concurrent enable and disable from one state merge to
enabled. -/
theorem enable_wins (s : DotStore Unit) (dot : Dot) (fresh : ¬ s.ctx dot) :
    enabledEW (join (assign s (fun _ => True) () dot) (clear s (fun _ => True))) :=
  add_survives _ _ () dot (Or.inl rfl) fresh

/-- **Disable-wins.** Concurrent disable (the assign) and enable (the clear)
from one state merge to disabled. -/
theorem disable_wins (s : DotStore Unit) (dot : Dot) (fresh : ¬ s.ctx dot) :
    ¬ enabledDW (join (assign s (fun _ => True) () dot) (clear s (fun _ => True))) :=
  fun h => h (add_survives _ _ () dot (Or.inl rfl) fresh)

end DotStore

end Oak.Stdlib.Crdt
