import Oak.Stdlib.CrdtExtracted
import Oak.Stdlib.CrdtDotsLaws

/-!
# Oak.Stdlib.CrdtSyncLaws — causal delta anti-entropy

`stdlib/crdt_sync.oak` is the anti-entropy layer of `docs/spec/106-crdt.md`
section 15: Almeida, Shoker and Baquero, "Delta State Replicated Data
Types" (2018), section 6.1, Algorithm 2, with the receiver enforcing the
causal delta-merging condition (Definition 6). Two levels, kept apart.

**On the hand-written models** (`CrdtLattice.lean`, `CrdtDotsLaws.lean`;
nothing here mentions the extracted loops):

* `Semilattice.apply_interval` is the paper's Proposition 2 in the form the
  receiver uses: for any join-semilattice, if the receiver's state `x` is
  above the sender's state `xa`, then joining into `x`, one by one, the
  deltas that took the sender from `xa` to `xb` gives `x ⊔ xb` — exactly
  what a full-state merge would have given.
* `Sync.Inv` is the invariant of a dot store that out-of-order deltas break
  and full-state merges keep: every entry's dot is observed, a dot is
  attached to one key, the context is a version vector (per actor, a prefix
  of the sequence numbers), and no entry of an actor is followed in the
  context by a later event of that actor on the same element or key (the
  "group": the element for a set, the map key for a map of registers).
  `Inv.bounded`: such a store holds **at most one entry per actor per
  group**. `inv_bottom`, `Inv.join`, `Inv.assign`, `Inv.clear`: the empty
  store has it; the join keeps it; so do the mutators, an `assign` under
  the actor's next dot that drops the actor's entries of the group, and
  any `clear`.
* `Inv.interval`, `interval_bounded`: **a receiver that satisfies the
  causal delta-merging condition keeps the invariant, and so the bound,
  when it applies a delta-interval**, at every delta of the interval
  (`interval_prefix_bounded`).
* `out_of_order_unbounded`: the hypothesis is needed. A second add of an
  element, applied without the removal that preceded it to a store that
  has the invariant (`firstAdd_inv`), leaves two entries of one actor.

**Over the extraction of the Oak source** (`CrdtExtracted.lean`), for every
input and every fuel: a call that reports an error returns the state, the
log and the destination buffer it was given (`sync_record_failure_frame`,
`sync_collect_failure_frame`, `sync_send_failure_frame`,
`sync_ack_encode_failure_frame`, `sync_receive_failure_frame`). The scratch
of `sync_receive_changes` is outside the frame: a refused full state may have been
decoded into it.

Not proved: that the Oak loops compute the model's join (`sync_apply`,
`sync_join`, the log and the message encoding are related to the definitions
of section 15 by `compiler/e2e_stdlib_crdt_sync_test.go`, not by a
theorem); that a successful `sync_receive_changes` that stops early has applied
exactly the deltas below the `seen` it returns; the protocol itself — that
`seen` and the acknowledgements make the hypothesis of `Inv.interval` true
in every execution, and that every replica's state has `Inv` in every
reachable state — which is model-checked on bounded instances
(`spec/tla/crdt/CausalSync.tla`) and tested, not proved; the counter-valued
map's increment, whose drop is by actor and not by key, against `Inv`.
-/

namespace Oak.Stdlib.Crdt

namespace Semilattice

variable {α : Type} (L : Semilattice α)

/-- **The causal delta-merging condition is enough** (Almeida et al. 2018,
Proposition 2). If the receiver's state `x` is above the sender's state
`xa`, joining the deltas `ds` into `x` one after another gives the join of
`x` with the sender's state after those deltas. -/
theorem apply_interval (x xa : α) (ds : List α) (h : L.le xa x) :
    L.apply x ds = L.join x (L.apply xa ds) := by
  induction ds generalizing x xa with
  | nil =>
    show x = L.join x xa
    rw [L.comm]
    exact h.symm
  | cons d rest ih =>
    show L.apply (L.join x d) rest = L.join x (L.apply (L.join xa d) rest)
    rw [ih (L.join x d) (L.join xa d) (L.join_mono h (L.le_refl d)), L.assoc]
    have hd : L.le d (L.apply (L.join xa d) rest) :=
      L.le_trans (L.le_join_right xa d) (L.apply_ge_init _ rest)
    exact congrArg (L.join x) hd

end Semilattice

namespace Sync

open DotStore

variable {κ γ : Type}

/-- At most one entry per actor per group: per element for a set (`g` the
identity), per map key for a map of registers. -/
def Bounded (g : κ → γ) (s : DotStore κ) : Prop :=
  ∀ k₁ k₂ a n₁ n₂, s.entries (k₁, (a, n₁)) → s.entries (k₂, (a, n₂)) → g k₁ = g k₂ →
    k₁ = k₂ ∧ n₁ = n₂

/-- The invariant of a store that has only seen full-state merges, or
deltas under the causal delta-merging condition. `grp` gives the group of
the event each dot names; `g` the group of a key. -/
structure Inv (grp : Dot → γ) (g : κ → γ) (s : DotStore κ) : Prop where
  observed : ∀ e, s.entries e → s.ctx e.2
  functional : ∀ k₁ k₂ d, s.entries (k₁, d) → s.entries (k₂, d) → k₁ = k₂
  tagged : ∀ k d, s.entries (k, d) → g k = grp d
  /-- The context is a version vector: a prefix of each actor's dots. -/
  vector : ∀ a n m, s.ctx (a, n) → m ≤ n → 0 < m → s.ctx (a, m)
  positive : ∀ a, ¬ s.ctx (a, 0)
  /-- An entry is its actor's latest observed event of its group. -/
  latest : ∀ k a n m, s.entries (k, (a, n)) → n < m → s.ctx (a, m) → grp (a, m) ≠ grp (a, n)

theorem Inv.entry_pos {grp : Dot → γ} {g : κ → γ} {s : DotStore κ} (h : Inv grp g s) {k : κ} {a n : Nat}
    (he : s.entries (k, (a, n))) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact absurd (h.observed _ he) (h.positive a)
  · exact h0

/-- **The bound.** A store with the invariant holds at most one entry per
actor per group. -/
theorem Inv.bounded {grp : Dot → γ} {g : κ → γ} {s : DotStore κ} (h : Inv grp g s) : Bounded g s := by
  intro k₁ k₂ a n₁ n₂ h₁ h₂ hg
  have t₁ : g k₁ = grp (a, n₁) := h.tagged _ _ h₁
  have t₂ : g k₂ = grp (a, n₂) := h.tagged _ _ h₂
  have hn : n₁ = n₂ := by
    rcases Nat.lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · exact absurd (t₂.symm.trans (hg.symm.trans t₁)) (h.latest k₁ a n₁ n₂ h₁ hlt (h.observed _ h₂))
    · exact heq
    · exact absurd (t₁.symm.trans (hg.trans t₂)) (h.latest k₂ a n₂ n₁ h₂ hgt (h.observed _ h₁))
  subst hn
  exact ⟨h.functional k₁ k₂ _ h₁ h₂, rfl⟩

/-- The empty store has the invariant. -/
theorem inv_bottom (grp : Dot → γ) (g : κ → γ) : Inv grp g (bottom : DotStore κ) where
  observed := fun _ h => h
  functional := fun _ _ _ h _ => h.elim
  tagged := fun _ _ h => h.elim
  vector := fun _ _ _ h _ _ => h
  positive := fun _ h => h
  latest := fun _ _ _ _ h _ _ => h.elim

/-- **A full-state merge keeps the invariant.** -/
theorem Inv.join {grp : Dot → γ} {g : κ → γ} {a b : DotStore κ} (ha : Inv grp g a) (hb : Inv grp g b) :
    Inv grp g (DotStore.join a b) where
  observed := join_observed a b ha.observed hb.observed
  functional := by
    intro k₁ k₂ d h₁ h₂
    have h₁' : (a.entries (k₁, d) ∧ b.entries (k₁, d)) ∨ (a.entries (k₁, d) ∧ ¬ b.ctx d) ∨
        (b.entries (k₁, d) ∧ ¬ a.ctx d) := h₁
    have h₂' : (a.entries (k₂, d) ∧ b.entries (k₂, d)) ∨ (a.entries (k₂, d) ∧ ¬ b.ctx d) ∨
        (b.entries (k₂, d) ∧ ¬ a.ctx d) := h₂
    rcases h₁' with ⟨x₁, y₁⟩ | ⟨x₁, n₁⟩ | ⟨y₁, n₁⟩
    · rcases h₂' with ⟨x₂, _⟩ | ⟨x₂, _⟩ | ⟨y₂, _⟩
      · exact ha.functional _ _ _ x₁ x₂
      · exact ha.functional _ _ _ x₁ x₂
      · exact hb.functional _ _ _ y₁ y₂
    · rcases h₂' with ⟨x₂, _⟩ | ⟨x₂, _⟩ | ⟨y₂, _⟩
      · exact ha.functional _ _ _ x₁ x₂
      · exact ha.functional _ _ _ x₁ x₂
      · exact absurd (hb.observed _ y₂) n₁
    · rcases h₂' with ⟨_, y₂⟩ | ⟨x₂, _⟩ | ⟨y₂, _⟩
      · exact hb.functional _ _ _ y₁ y₂
      · exact absurd (ha.observed _ x₂) n₁
      · exact hb.functional _ _ _ y₁ y₂
  tagged := by
    intro k d h
    have h' : (a.entries (k, d) ∧ b.entries (k, d)) ∨ (a.entries (k, d) ∧ ¬ b.ctx d) ∨
        (b.entries (k, d) ∧ ¬ a.ctx d) := h
    rcases h' with ⟨x, _⟩ | ⟨x, _⟩ | ⟨y, _⟩
    · exact ha.tagged _ _ x
    · exact ha.tagged _ _ x
    · exact hb.tagged _ _ y
  vector := by
    intro c n m h hm hpos
    have h' : a.ctx (c, n) ∨ b.ctx (c, n) := h
    show a.ctx (c, m) ∨ b.ctx (c, m)
    rcases h' with h | h
    · exact Or.inl (ha.vector c n m h hm hpos)
    · exact Or.inr (hb.vector c n m h hm hpos)
  positive := by
    intro c h
    have h' : a.ctx (c, 0) ∨ b.ctx (c, 0) := h
    rcases h' with h | h
    · exact ha.positive c h
    · exact hb.positive c h
  latest := by
    intro k c n m he hlt hc
    have he' : (a.entries (k, (c, n)) ∧ b.entries (k, (c, n))) ∨ (a.entries (k, (c, n)) ∧ ¬ b.ctx (c, n)) ∨
        (b.entries (k, (c, n)) ∧ ¬ a.ctx (c, n)) := he
    have hc' : a.ctx (c, m) ∨ b.ctx (c, m) := hc
    rcases he' with ⟨x, y⟩ | ⟨x, nb⟩ | ⟨y, na⟩
    · rcases hc' with hc | hc
      · exact ha.latest k c n m x hlt hc
      · exact hb.latest k c n m y hlt hc
    · rcases hc' with hc | hc
      · exact ha.latest k c n m x hlt hc
      · -- b has seen a later event of the actor, so, its context being a
        -- vector, it has seen this one: the entry would not have survived.
        exact absurd (hb.vector c m n hc (Nat.le_of_lt hlt) (ha.entry_pos x)) nb
    · rcases hc' with hc | hc
      · exact absurd (ha.vector c m n hc (Nat.le_of_lt hlt) (hb.entry_pos y)) na
      · exact hb.latest k c n m y hlt hc

/-- **A local update keeps the invariant**: `assign` under the actor's next
dot `(a, n)` — unobserved, with every earlier dot of the actor observed —
that drops, among others, every entry of the actor in the new entry's
group. That is the add of the add-wins set (the element's entries are
dropped), the write of the multi-value register and the enable of a flag
(everything is), and the put of a map of registers (the key's entries
are). -/
theorem Inv.assign {grp : Dot → γ} {g : κ → γ} {s : DotStore κ} (h : Inv grp g s) (drop : κ → Prop)
    (key : κ) (a n : Nat) (hpos : 0 < n) (fresh : ¬ s.ctx (a, n))
    (next : ∀ m, 0 < m → m < n → s.ctx (a, m)) (htag : grp (a, n) = g key)
    (hdrop : ∀ k m, s.entries (k, (a, m)) → g k = g key → drop k) :
    Inv grp g (DotStore.assign s drop key (a, n)) where
  observed := by
    intro e he
    have he' : e = (key, (a, n)) ∨ (s.entries e ∧ ¬ drop e.1) := he
    show e.2 = (a, n) ∨ s.ctx e.2
    rcases he' with he | ⟨he, _⟩
    · exact Or.inl (congrArg Prod.snd he)
    · exact Or.inr (h.observed e he)
  functional := by
    intro k₁ k₂ d h₁ h₂
    have h₁' : (k₁, d) = (key, (a, n)) ∨ (s.entries (k₁, d) ∧ ¬ drop k₁) := h₁
    have h₂' : (k₂, d) = (key, (a, n)) ∨ (s.entries (k₂, d) ∧ ¬ drop k₂) := h₂
    rcases h₁' with e₁ | ⟨x₁, _⟩
    · rcases h₂' with e₂ | ⟨x₂, _⟩
      · exact (congrArg Prod.fst e₁).trans (congrArg Prod.fst e₂).symm
      · have hd : d = (a, n) := congrArg Prod.snd e₁
        exact absurd (hd ▸ h.observed _ x₂) fresh
    · rcases h₂' with e₂ | ⟨x₂, _⟩
      · have hd : d = (a, n) := congrArg Prod.snd e₂
        exact absurd (hd ▸ h.observed _ x₁) fresh
      · exact h.functional _ _ _ x₁ x₂
  tagged := by
    intro k d hk
    have hk' : (k, d) = (key, (a, n)) ∨ (s.entries (k, d) ∧ ¬ drop k) := hk
    rcases hk' with e | ⟨x, _⟩
    · have hk : k = key := congrArg Prod.fst e
      have hd : d = (a, n) := congrArg Prod.snd e
      rw [hk, hd]
      exact htag.symm
    · exact h.tagged _ _ x
  vector := by
    intro c n' m hc hm hm0
    have hc' : (c, n') = (a, n) ∨ s.ctx (c, n') := hc
    show (c, m) = (a, n) ∨ s.ctx (c, m)
    rcases hc' with e | hc
    · have hca : c = a := congrArg Prod.fst e
      have hn : n' = n := congrArg Prod.snd e
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · exact Or.inr (hca ▸ next m hm0 (hn ▸ hlt))
      · exact Or.inl (by rw [hca, heq, hn])
    · exact Or.inr (h.vector c n' m hc hm hm0)
  positive := by
    intro c hc
    have hc' : (c, 0) = (a, n) ∨ s.ctx (c, 0) := hc
    rcases hc' with e | hc
    · have hn : 0 = n := congrArg Prod.snd e
      omega
    · exact h.positive c hc
  latest := by
    intro k c n' m he hlt hc
    have he' : (k, (c, n')) = (key, (a, n)) ∨ (s.entries (k, (c, n')) ∧ ¬ drop k) := he
    have hc' : (c, m) = (a, n) ∨ s.ctx (c, m) := hc
    rcases he' with e | ⟨x, nd⟩
    · -- The new entry: nothing of the actor is observed above it.
      have hd : (c, n') = (a, n) := congrArg Prod.snd e
      have hca : c = a := congrArg Prod.fst hd
      have hn : n' = n := congrArg Prod.snd hd
      rcases hc' with e₃ | hc
      · have hm : m = n := congrArg Prod.snd e₃
        omega
      · have hc₂ : s.ctx (a, m) := hca ▸ hc
        exact absurd (h.vector a m n hc₂ (by omega) hpos) fresh
    · rcases hc' with e₃ | hc
      · -- The new dot above an older entry of the same actor: that entry
        -- was dropped, unless it is of another group.
        have hca : c = a := congrArg Prod.fst e₃
        have hm : m = n := congrArg Prod.snd e₃
        intro heq
        have x' : s.entries (k, (a, n')) := hca ▸ x
        have t : g k = grp (a, n') := h.tagged _ _ x'
        have heq' : grp (a, n) = grp (a, n') := by
          rw [hca, hm] at heq
          exact heq
        exact nd (hdrop k n' x' (t.trans (heq'.symm.trans htag)))
      · exact h.latest k c n' m x hlt hc

/-- **A removal keeps the invariant**: `clear` removes entries and leaves
the context alone. -/
theorem Inv.clear {grp : Dot → γ} {g : κ → γ} {s : DotStore κ} (h : Inv grp g s) (drop : κ → Prop) :
    Inv grp g (DotStore.clear s drop) where
  observed := fun e he => h.observed e (he : s.entries e ∧ ¬ drop e.1).1
  functional := fun k₁ k₂ d h₁ h₂ =>
    h.functional k₁ k₂ d (h₁ : s.entries (k₁, d) ∧ ¬ drop k₁).1 (h₂ : s.entries (k₂, d) ∧ ¬ drop k₂).1
  tagged := fun k d hk => h.tagged k d (hk : s.entries (k, d) ∧ ¬ drop k).1
  vector := h.vector
  positive := h.positive
  latest := fun k a n m he hlt hc => h.latest k a n m (he : s.entries (k, (a, n)) ∧ ¬ drop k).1 hlt hc

/-- **A contiguous delta-interval keeps the invariant.** The receiver's
state `x` has the invariant and is above the sender's state `xa` (the
causal delta-merging condition); `ds` are the deltas that took the sender
from `xa` to a state that has the invariant. Then the receiver's state
after joining `ds`, one by one, has the invariant. -/
theorem Inv.interval {grp : Dot → γ} {g : κ → γ} {x xa : DotStore κ} {ds : List (DotStore κ)}
    (hx : Inv grp g x) (hb : Inv grp g ((lattice κ).apply xa ds)) (hle : (lattice κ).le xa x) :
    Inv grp g ((lattice κ).apply x ds) := by
  rw [(lattice κ).apply_interval x xa ds hle]
  exact hx.join hb

/-- **Contiguous intervals preserve the per-actor bound.** -/
theorem interval_bounded {grp : Dot → γ} {g : κ → γ} {x xa : DotStore κ} {ds : List (DotStore κ)}
    (hx : Inv grp g x) (hb : Inv grp g ((lattice κ).apply xa ds)) (hle : (lattice κ).le xa x) :
    Bounded g ((lattice κ).apply x ds) :=
  (hx.interval hb hle).bounded

/-- The bound holds after every delta of the interval, not only at its
end: each prefix of a contiguous interval is a contiguous interval. `mid`
is the sender's state after the prefix `ds₁`. -/
theorem interval_prefix_bounded {grp : Dot → γ} {g : κ → γ} {x xa : DotStore κ}
    {ds₁ : List (DotStore κ)} (hx : Inv grp g x) (hmid : Inv grp g ((lattice κ).apply xa ds₁))
    (hle : (lattice κ).le xa x) : Bounded g ((lattice κ).apply x ds₁) :=
  interval_bounded hx hmid hle

/-- The store of a replica that holds actor 0's first add of element 7. -/
def firstAdd : DotStore Nat where
  entries := fun e => e = (7, (0, 1))
  ctx := fun c => c = (0, 1)

/-- The delta of actor 0's second add of element 7, made after a removal:
it observed nothing, so its context is its own dot. -/
def secondAdd : DotStore Nat where
  entries := fun e => e = (7, (0, 2))
  ctx := fun c => c = (0, 2)

theorem firstAdd_inv : Inv (fun _ => (7 : Nat)) id firstAdd where
  observed := by
    intro e he
    have he' : e = (7, (0, 1)) := he
    show e.2 = (0, 1)
    rw [he']
  functional := by
    intro k₁ k₂ d h₁ h₂
    have h₁' : (k₁, d) = (7, (0, 1)) := h₁
    have h₂' : (k₂, d) = (7, (0, 1)) := h₂
    exact (congrArg Prod.fst h₁').trans (congrArg Prod.fst h₂').symm
  tagged := by
    intro k d hk
    have hk' : (k, d) = (7, (0, 1)) := hk
    exact congrArg Prod.fst hk'
  vector := by
    intro a n m hc hm hpos
    have hc' : (a, n) = (0, 1) := hc
    have ha : a = 0 := congrArg Prod.fst hc'
    have hn : n = 1 := congrArg Prod.snd hc'
    show (a, m) = (0, 1)
    have hm1 : m = 1 := by omega
    rw [ha, hm1]
  positive := by
    intro a hc
    have hc' : (a, 0) = (0, 1) := hc
    have h01 : (0 : Nat) = 1 := congrArg Prod.snd hc'
    omega
  latest := by
    intro k a n m he hlt hc
    have he' : (k, (a, n)) = (7, (0, 1)) := he
    have hc' : (a, m) = (0, 1) := hc
    have hn : n = 1 := congrArg Prod.snd (congrArg Prod.snd he')
    have hm : m = 1 := congrArg Prod.snd hc'
    omega

/-- **Without the condition the bound fails.** A replica that holds an
actor's first add of an element and is given the delta of that actor's
second add, without the removal between them, holds two entries of the
actor for the element. -/
theorem out_of_order_unbounded : ¬ Bounded id (DotStore.join firstAdd secondAdd) := by
  intro hb
  have first : (DotStore.join firstAdd secondAdd).entries (7, (0, 1)) :=
    Or.inr (Or.inl ⟨rfl, fun h => absurd (congrArg Prod.snd (h : ((0 : Nat), (1 : Nat)) = (0, 2))) (by decide)⟩)
  have second : (DotStore.join firstAdd secondAdd).entries (7, (0, 2)) :=
    Or.inr (Or.inr ⟨rfl, fun h => absurd (congrArg Prod.snd (h : ((0 : Nat), (2 : Nat)) = (0, 1))) (by decide)⟩)
  have h12 : (1 : Nat) = 2 := (hb 7 7 0 1 2 first second rfl).2
  omega

end Sync

/-! ## Failure frames of the extracted layer

Theorems about `Oak/Stdlib/CrdtExtracted.lean`, for every input and every
fuel: no size or range hypothesis. -/

/-- **A refused `sync_record` leaves the log's slots unchanged**: every
check precedes the first store. -/
theorem sync_record_failure_frame (slots out : Array SyncSlot) (log : SyncLog) (delta : Delta)
    (dead : Array Dotted) (fuel : Nat) (e : Error)
    (h : sync_record slots log delta dead fuel = some (.Err e, out)) : out = slots := by
  unfold sync_record at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h; exact h.2.symm
  · split at h
    · simp at h
    · split at h
      · simp at h; exact h.2.symm
      · simp [Option.bind_eq_some_iff] at h
        rcases h with ⟨_, _, h⟩ | ⟨_, h⟩
        · exact h.symm
        · (repeat' split at h) <;> simp [Option.bind_eq_some_iff] at h

/-- **A refused `sync_collect` leaves the log's slots unchanged**, and its
only error is `ShapeMismatch`. -/
theorem sync_collect_failure_frame (slots out : Array SyncSlot) (log : SyncLog) (acked : Array UInt64)
    (fuel : Nat) (e : Error) (h : sync_collect slots log acked fuel = some (.Err e, out)) :
    out = slots ∧ e = .ShapeMismatch := by
  unfold sync_collect at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h; exact ⟨h.2.symm, h.1.symm⟩
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨a, _, h⟩ := h
    (repeat' split at h) <;> simp [Option.bind_eq_some_iff] at h

theorem sync_send_state_failure_frame (dst out : Array UInt8) (log : SyncLog) (entries : Array Dotted)
    (vv : Array UInt64) (fuel : Nat) (e : Error)
    (h : sync_send_state dst log entries vv fuel = some (.Err e, out)) : out = dst := by
  unfold sync_send_state at h
  simp [Option.bind_eq_some_iff] at h
  rcases h with ⟨_, _, h⟩ | ⟨_, a, _, b, _, h⟩
  · exact h.symm
  · split at h
    · simp at h; exact h.2.symm
    · simp [Option.bind_eq_some_iff] at h

theorem sync_send_deltas_failure_frame (dst out : Array UInt8) (slots : Array SyncSlot) (log : SyncLog)
    (acked : UInt64) (fuel : Nat) (e : Error)
    (h : sync_send_deltas dst slots log acked fuel = some (.Err e, out)) : out = dst := by
  unfold sync_send_deltas at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨a, _, a1, _, a2, _, a3, a4, a5, _, h⟩ := h
  split at h
  · simp at h; exact h.2.symm
  · simp [Option.bind_eq_some_iff] at h

/-- **A refused `sync_send_changes` writes nothing**: a state that is not valid, a
buffer too short for the state or for one record, a slot count that is not
the log's. -/
theorem sync_send_failure_frame (dst out : Array UInt8) (slots : Array SyncSlot) (log : SyncLog)
    (acked : UInt64) (entries : Array Dotted) (vv : Array UInt64) (fuel : Nat) (e : Error)
    (h : sync_send_changes dst slots log acked entries vv fuel = some (.Err e, out)) : out = dst := by
  unfold sync_send_changes at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h; exact h.2.symm
  · split at h
    · simp at h
    · split at h
      · cases hs : sync_send_state dst log entries vv fuel with
        | none => simp [hs] at h
        | some p =>
          simp [hs] at h
          exact sync_send_state_failure_frame dst out log entries vv fuel e (by rw [hs, ← h.1, ← h.2])
      · cases hs : sync_send_deltas dst slots log acked fuel with
        | none => simp [hs] at h
        | some p =>
          simp [hs] at h
          exact sync_send_deltas_failure_frame dst out slots log acked fuel e (by rw [hs, ← h.1, ← h.2])

/-- **A refused `sync_ack_encode` writes nothing**, and its only error is
`Full`. -/
theorem sync_ack_encode_failure_frame (dst out : Array UInt8) (seen : UInt64) (refused : Bool)
    (fuel : Nat) (e : Error) (h : sync_ack_encode dst seen refused fuel = some (.Err e, out)) :
    out = dst ∧ e = .Full := by
  unfold sync_ack_encode at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨size, _, h2⟩
  split at h2
  · simp at h2; exact ⟨h2.2.symm, h2.1.symm⟩
  · simp [Option.bind_eq_some_iff] at h2

/-- Deciding whether a delta can be applied returns the state it was
given. -/
theorem sync_fits_frame (entries out : Array Dotted) (count : UInt32) (vv out_vv : Array UInt64)
    (src : Array UInt8) (start : UInt32) (fuel : Nat) (r : Bool)
    (h : sync_fits entries count vv src start fuel = some (r, out, out_vv)) :
    out = entries ∧ out_vv = vv := by
  unfold sync_fits at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  simp at h
  exact ⟨h.2.1.symm, h.2.2.symm⟩

/-- Counting the join of a full state returns the state it was given. -/
theorem sync_join_count_frame (entries out : Array Dotted) (count : UInt32) (vv out_vv : Array UInt64)
    (other out_other : Array Dotted) (n : UInt32) (other_vv out_other_vv : Array UInt64) (fuel : Nat)
    (k : UInt64)
    (h : sync_join_count entries count vv other n other_vv fuel =
      some (k, out, out_vv, out_other, out_other_vv)) : out = entries ∧ out_vv = vv := by
  unfold sync_join_count at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  simp at h
  exact ⟨h.2.1.symm, h.2.2.1.symm⟩

/-- A deltas message whose first delta does not fit leaves the state and
the log unchanged, and that is the only error of this path. -/
theorem sync_receive_deltas_failure_frame (entries out : Array Dotted) (size : UInt32)
    (vv out_vv : Array UInt64) (slots out_slots : Array SyncSlot) (log : SyncLog) (seen : UInt64)
    (src : Array UInt8) (head : SyncHead) (fuel : Nat) (e : Error)
    (h : sync_receive_deltas entries size vv slots log seen src head fuel =
      some (.Err e, out, out_vv, out_slots)) : out = entries ∧ out_vv = vv ∧ out_slots = slots := by
  unfold sync_receive_deltas at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p, _, h2⟩
  cases hf : sync_fits entries size vv src p.1 fuel with
  | none => simp [hf] at h2
  | some q =>
    obtain ⟨fits, mid, mid_vv⟩ := q
    obtain ⟨hm, hv⟩ := sync_fits_frame entries mid size vv mid_vv src p.1 fuel fits hf
    subst hm; subst hv
    simp [hf] at h2
    cases fits
    · simp at h2
      exact ⟨h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.symm⟩
    · simp [Option.bind_eq_some_iff] at h2
      obtain ⟨a, a1, a2, a3, ⟨_, _, _, _, _, _, _, _, _, _, hok, _⟩, ha, _⟩ := h2
      subst ha
      simp at hok

/-- A refused full state leaves the entries and the vector unchanged. The
scratch is not in the frame: the state was decoded into it. -/
theorem sync_receive_state_failure_frame (entries out : Array Dotted) (size : UInt32)
    (vv out_vv : Array UInt64) (log : SyncLog) (src : Array UInt8) (head : SyncHead)
    (scratch out_scratch : Array Dotted) (scratch_vv out_scratch_vv : Array UInt64) (fuel : Nat) (e : Error)
    (h : sync_receive_state entries size vv log src head scratch scratch_vv fuel =
      some (.Err e, out, out_vv, out_scratch, out_scratch_vv)) : out = entries ∧ out_vv = vv := by
  unfold sync_receive_state at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h; exact ⟨h.2.1.symm, h.2.2.1.symm⟩
  · split at h
    · simp at h; exact ⟨h.2.1.symm, h.2.2.1.symm⟩
    · simp [Option.bind_eq_some_iff] at h
      obtain ⟨a, a1, a2, a3, b, ⟨a4, a5, a6, _, a7, a8, a9, a10, b1, hj, hif⟩, ha, h1, h2, _, _⟩ := h
      obtain ⟨he, hv⟩ := sync_join_count_frame entries a8 size vv a9 a5 a10 head.state.count a6 b1 fuel a7 hj
      subst he; subst hv; subst ha; subst h1; subst h2
      split at hif
      · simp at hif
        exact ⟨hif.2.1.symm, hif.2.2.1.symm⟩
      · simp [Option.bind_eq_some_iff] at hif

/-- **A refused `sync_receive_changes` leaves the state and the log unchanged**:
the entries, the vector and the log's slots are the ones it was given, for
every error — a malformed message, a dot out of range, a mismatched shape,
an exhausted sequence number, a full state that does not fit the scratch or
the store, a first delta that does not fit. -/
theorem sync_receive_failure_frame (entries out : Array Dotted) (count : UInt32) (vv out_vv : Array UInt64)
    (slots out_slots : Array SyncSlot) (log : SyncLog) (seen : UInt64) (src : Array UInt8)
    (scratch out_scratch : Array Dotted) (scratch_vv out_scratch_vv : Array UInt64) (fuel : Nat) (e : Error)
    (h : sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel =
      some (.Err e, out, out_vv, out_slots, out_scratch, out_scratch_vv)) :
    out = entries ∧ out_vv = vv ∧ out_slots = slots := by
  unfold sync_receive_changes at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scanned, _, h2⟩
  cases scanned with
  | Err e' => simp at h2; exact ⟨h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.1.symm⟩
  | Ok head =>
    simp only at h2
    split at h2
    · simp at h2; exact ⟨h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.1.symm⟩
    · split at h2
      · simp at h2
      · split at h2
        · simp at h2
        · split at h2
          · simp at h2; exact ⟨h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.1.symm⟩
          · split at h2
            · cases hs : sync_receive_state entries count vv log src head scratch scratch_vv fuel with
              | none => simp [hs] at h2
              | some p =>
                obtain ⟨r, o, ov, os, osv⟩ := p
                simp [hs] at h2
                obtain ⟨hr, ho, hov, hsl, _, _⟩ := h2
                subst hr
                obtain ⟨he, hv⟩ :=
                  sync_receive_state_failure_frame entries o count vv ov log src head scratch os scratch_vv osv
                    fuel e hs
                exact ⟨ho.symm.trans he, hov.symm.trans hv, hsl.symm⟩
            · cases hs : sync_receive_deltas entries count vv slots log seen src head fuel with
              | none => simp [hs] at h2
              | some p =>
                obtain ⟨r, o, ov, os⟩ := p
                simp [hs] at h2
                obtain ⟨hr, ho, hov, hos, _, _⟩ := h2
                subst hr
                obtain ⟨he, hv, hl⟩ :=
                  sync_receive_deltas_failure_frame entries o count vv ov slots os log seen src head fuel e hs
                exact ⟨ho.symm.trans he, hov.symm.trans hv, hos.symm.trans hl⟩

end Oak.Stdlib.Crdt
