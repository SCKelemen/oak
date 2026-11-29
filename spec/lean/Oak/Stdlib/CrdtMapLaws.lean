import Oak.Stdlib.CrdtDotsLaws

/-!
# Oak.Stdlib.CrdtMapLaws — the observed-remove map of `crdt`, as a model

An abstract, hand-written model of the observed-remove map of
`stdlib/crdt_dots.oak` (`ormap_*`), following Almeida, Shoker and Baquero,
"Delta State Replicated Data Types" (2018), section 7, figure 17 (`ORMap`,
`Causal⟨DotMap⟨K, V⟩⟩` with one causal context shared by the map and its
values), flattened onto the dot store of `CrdtDotsLaws.lean`: the key of an
entry is a pair `(map key, embedded value)`. The Oak code packs the pair
into one word, the map key in the high 32 bits and the value in the low 32;
nothing here mentions that packing, the 32-bit bounds, the range searches
or the extracted loops. The Oak code is related to this model by
`compiler/e2e_stdlib_crdt_ormap_test.go`, whose Go model is these
definitions (`clear` and `assign` over the entries of one map key, the
dot-store `join`) compared with the compiled package after every operation.

Everything in this file is at the level of the abstract model. Two parts:

* **The generic composition** (`Semilattice.map`, `Semilattice.map_lattice`):
  a map, as a function from keys into a join-semilattice merged key by key,
  is a join-semilattice whenever the value type is one. This is
  `Semilattice.pi`. It is the composition Oak cannot express as one generic
  type; it has no removal.
* **The observed-remove map** (`namespace OrMap`), over
  `DotStore (κ × ν)`. Its merge is `DotStore.join`, so convergence is
  `DotStore.lattice`'s (`OrMap.converges`), and seen key by key that join
  is the join of the per-key dot stores under the one shared context
  (`OrMap.slice_join`, `OrMap.slices_join`): the generic composition
  applied to the slices. Proved for the model:
  * key removal is `clear` and put is `assign`, so each equals the join of
    the state with its delta (`OrMap.remove_eq_join_delta`,
    `OrMap.put_eq_join_delta`) and keeps states valid;
  * **update-wins**: a put and a removal of one key, performed concurrently
    from one valid state, merge in either order to a state in which the key
    is present with exactly the new entry (`OrMap.update_wins`); the same
    for any update that is an `assign` under the key
    (`OrMap.update_survives`), in particular an element added to a
    set-valued key (`OrMap.set_update_wins`);
  * a removal cancels exactly the entries it had observed
    (`OrMap.remove_observed_only`);
  * other keys are untouched by a put, by a removal, and by the merge of a
    concurrent update and removal (`OrMap.put_frame`, `OrMap.remove_frame`,
    `OrMap.concurrent_frame`);
  * for the counter-valued map (the causal counter: one entry per actor
    holding that actor's accumulated count), the value after the merge of a
    concurrent increment and removal is the increment's contribution, the
    count of the incrementer's new entry (`OrMap.counter_update_wins`), and
    the value after a removal is zero (`OrMap.counter_remove_value`).

Not proved here: that the value relation `OrMap.CounterValue` is
functional, an increment's effect on the value at one replica, and
anything about the Oak code (the packing, `ormap_range`, the checked
32-bit count, the atomic replace of the counter's entry).
-/

namespace Oak.Stdlib.Crdt

/-! ## The generic composition: a map into a lattice is a lattice -/

namespace Semilattice

/-- A map as a function from keys into the value lattice, merged key by
key: `pi`, under the name the map uses. -/
def map (κ : Type) {α : Type} (V : Semilattice α) : Semilattice (κ → α) := pi κ V

/-- **The map is a lattice whenever the value type is.** For any
join-semilattice `V` of values and any key type, the key-by-key merge of
maps is commutative, associative and idempotent, and it is the value merge
at every key. -/
theorem map_lattice (κ : Type) {α : Type} (V : Semilattice α) :
    (∀ f g : κ → α, (map κ V).join f g = (map κ V).join g f) ∧
    (∀ f g h : κ → α, (map κ V).join ((map κ V).join f g) h = (map κ V).join f ((map κ V).join g h)) ∧
    (∀ f : κ → α, (map κ V).join f f = f) ∧
    (∀ (f g : κ → α) (k : κ), (map κ V).join f g k = V.join (f k) (g k)) :=
  ⟨(map κ V).comm, (map κ V).assoc, (map κ V).idem, fun _ _ _ => rfl⟩

/-- The order of the map is the order of the values at every key. -/
theorem map_le (κ : Type) {α : Type} (V : Semilattice α) (f g : κ → α) :
    (map κ V).le f g ↔ ∀ k, V.le (f k) (g k) :=
  pi_le V f g

/-- Strong eventual consistency of the map follows from the values'. -/
theorem map_converges (κ : Type) {α : Type} (V : Semilattice α) (s : κ → α) (first second : List (κ → α))
    (same : ∀ x, x ∈ first ↔ x ∈ second) : (map κ V).apply s first = (map κ V).apply s second :=
  (map κ V).converges s first second same

end Semilattice

/-! ## The observed-remove map over the dot store -/

namespace OrMap

variable {κ ν : Type}

/-- The entries of map key `k`: what a removal of `k` clears and a put of
`k` replaces. -/
def keyOf (k : κ) : κ × ν → Prop := fun e => e.1 = k

/-- Key removal: the observed entries of the key are cleared, the context
is unchanged (`ormap_remove`). -/
def remove (s : DotStore (κ × ν)) (k : κ) : DotStore (κ × ν) := DotStore.clear s (keyOf k)

/-- Put of the register-valued map: the observed entries of the key are
replaced by one entry (`ormap_put`). -/
def put (s : DotStore (κ × ν)) (k : κ) (v : ν) (dot : Dot) : DotStore (κ × ν) :=
  DotStore.assign s (keyOf k) (k, v) dot

/-- The key is present: some entry of it survives (`ormap_contains`). -/
def has (s : DotStore (κ × ν)) (k : κ) : Prop := ∃ v d, s.entries ((k, v), d)

/-- The value under one key, as a dot store of its own that shares the
map's context. -/
def slice (s : DotStore (κ × ν)) (k : κ) : DotStore ν where
  entries := fun e => s.entries ((k, e.1), e.2)
  ctx := s.ctx

/-- The map's join is, key by key, the join of the values under the shared
context (the `DotMap` join of Almeida et al. 2018, figure 12). -/
theorem slice_join (a b : DotStore (κ × ν)) (k : κ) :
    slice (DotStore.join a b) k = DotStore.join (slice a k) (slice b k) := rfl

/-- The same, as an instance of the generic composition: the slices of the
join are the key-by-key merge of the slices. -/
theorem slices_join (a b : DotStore (κ × ν)) :
    (fun k => slice (DotStore.join a b) k) =
      (Semilattice.map κ (DotStore.lattice ν)).join (fun k => slice a k) (fun k => slice b k) := rfl

/-- Convergence of the map is the dot store's: the same states under the
same join. -/
theorem converges (s : DotStore (κ × ν)) (first second : List (DotStore (κ × ν)))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (DotStore.lattice (κ × ν)).apply s first = (DotStore.lattice (κ × ν)).apply s second :=
  (DotStore.lattice (κ × ν)).converges s first second same

/-! ### Deltas and validity: instances of the dot-store laws -/

/-- **Delta law for key removal.** -/
theorem remove_eq_join_delta (s : DotStore (κ × ν)) (hs : s.Valid) (k : κ) :
    DotStore.join s (DotStore.clearDelta s (keyOf k)) = remove s k :=
  DotStore.clear_eq_join_delta s hs (keyOf k)

/-- **Delta law for put.** -/
theorem put_eq_join_delta (s : DotStore (κ × ν)) (hs : s.Valid) (k : κ) (v : ν) (dot : Dot)
    (fresh : ¬ s.ctx dot) : DotStore.join s (DotStore.assignDelta s (keyOf k) (k, v) dot) = put s k v dot :=
  DotStore.assign_eq_join_delta s hs (keyOf k) (k, v) dot fresh

theorem remove_valid (s : DotStore (κ × ν)) (hs : s.Valid) (k : κ) : (remove s k).Valid :=
  DotStore.clear_valid s hs (keyOf k)

theorem put_valid (s : DotStore (κ × ν)) (hs : s.Valid) (k : κ) (v : ν) (dot : Dot)
    (fresh : ¬ s.ctx dot) : (put s k v dot).Valid :=
  DotStore.assign_valid s hs (keyOf k) (k, v) dot fresh

/-! ### The mutators at one replica -/

/-- After a removal the key is absent. -/
theorem remove_not_has (s : DotStore (κ × ν)) (k : κ) : ¬ has (remove s k) k := by
  rintro ⟨v, d, _, h⟩
  exact h rfl

/-- After a put the key holds exactly the new entry. -/
theorem put_single (s : DotStore (κ × ν)) (k : κ) (v : ν) (dot : Dot) (v' : ν) (d : Dot) :
    (put s k v dot).entries ((k, v'), d) ↔ v' = v ∧ d = dot := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact ⟨(Prod.mk.inj (Prod.mk.inj h).1).2, (Prod.mk.inj h).2⟩
    · exact absurd rfl h
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

/-- Other keys are untouched by a put or a removal. -/
theorem put_frame (s : DotStore (κ × ν)) (k other : κ) (v v' : ν) (dot d : Dot) (hne : other ≠ k) :
    (put s k v dot).entries ((other, v'), d) ↔ s.entries ((other, v'), d) := by
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact absurd (Prod.mk.inj (Prod.mk.inj h).1).1 hne
    · exact h
  · exact fun h => Or.inr ⟨h, hne⟩

theorem remove_frame (s : DotStore (κ × ν)) (k other : κ) (v' : ν) (d : Dot) (hne : other ≠ k) :
    (remove s k).entries ((other, v'), d) ↔ s.entries ((other, v'), d) :=
  ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩

/-! ### Observed-remove, update-wins -/

/-- **A removal cancels exactly the entries it observed.** After merging
any state `a` with the removal of `k` performed at `s`, the surviving
entries of `k` are those of `a` that `s` had not observed. -/
theorem remove_observed_only (a s : DotStore (κ × ν)) (k : κ) (v : ν) (d : Dot) :
    (DotStore.join a (remove s k)).entries ((k, v), d) ↔ a.entries ((k, v), d) ∧ ¬ s.ctx d := by
  constructor
  · rintro (⟨_, _, h⟩ | h | ⟨⟨_, h⟩, _⟩)
    · exact absurd rfl h
    · exact h
    · exact absurd rfl h
  · exact fun h => Or.inr (Or.inl h)

/-- **An update concurrent with a removal survives, alone.** From one valid
state `s`, replica A performs an update of key `k` that is an `assign`
under the key (whatever it replaces) with a fresh dot, while replica B
removes `k`. In the merge the entries of `k` are exactly the new entry:
the update survives and everything the remover observed is gone. -/
theorem update_survives (s : DotStore (κ × ν)) (hs : s.Valid) (drop : κ × ν → Prop) (k : κ) (v : ν)
    (dot : Dot) (fresh : ¬ s.ctx dot) (v' : ν) (d : Dot) :
    (DotStore.join (DotStore.assign s drop (k, v) dot) (remove s k)).entries ((k, v'), d) ↔
      v' = v ∧ d = dot := by
  constructor
  · rintro (⟨_, _, h⟩ | ⟨h | ⟨h, _⟩, hn⟩ | ⟨⟨_, h⟩, _⟩)
    · exact absurd rfl h
    · exact ⟨(Prod.mk.inj (Prod.mk.inj h).1).2, (Prod.mk.inj h).2⟩
    · exact absurd (hs.observed _ h) hn
    · exact absurd rfl h
  · rintro ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨Or.inl rfl, fresh⟩)

/-- **Update-wins over a concurrent key removal.** From one valid state,
replica A puts `v` under `k` with a fresh dot while replica B removes `k`;
after the merge, in either order, the key is present and holds exactly the
new entry. -/
theorem update_wins (s : DotStore (κ × ν)) (hs : s.Valid) (k : κ) (v : ν) (dot : Dot)
    (fresh : ¬ s.ctx dot) :
    (has (DotStore.join (put s k v dot) (remove s k)) k ∧
      ∀ v' d, (DotStore.join (put s k v dot) (remove s k)).entries ((k, v'), d) ↔ v' = v ∧ d = dot) ∧
    (has (DotStore.join (remove s k) (put s k v dot)) k ∧
      ∀ v' d, (DotStore.join (remove s k) (put s k v dot)).entries ((k, v'), d) ↔ v' = v ∧ d = dot) := by
  have h : has (DotStore.join (put s k v dot) (remove s k)) k ∧
      ∀ v' d, (DotStore.join (put s k v dot) (remove s k)).entries ((k, v'), d) ↔ v' = v ∧ d = dot :=
    ⟨⟨v, dot, (update_survives s hs (keyOf k) k v dot fresh v dot).mpr ⟨rfl, rfl⟩⟩,
      update_survives s hs (keyOf k) k v dot fresh⟩
  exact ⟨h, by rw [DotStore.join_comm]; exact h⟩

/-- **Frame of the concurrent merge.** Merging a removal of `k` with a
concurrent update that replaces only entries of `k` leaves the entries of
every other key as they were. -/
theorem concurrent_frame (s : DotStore (κ × ν)) (drop : κ × ν → Prop) (k other : κ) (v v' : ν)
    (dot d : Dot) (within : ∀ e, drop e → e.1 = k) (hne : other ≠ k) :
    (DotStore.join (DotStore.assign s drop (k, v) dot) (remove s k)).entries ((other, v'), d) ↔
      s.entries ((other, v'), d) := by
  constructor
  · rintro (⟨_, h, _⟩ | ⟨h | ⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩)
    · exact h
    · exact absurd (Prod.mk.inj (Prod.mk.inj h).1).1 hne
    · exact h
    · exact h
  · exact fun h => Or.inl ⟨Or.inr ⟨h, fun hd => hne (within _ hd)⟩, h, hne⟩

/-! ### The set-valued map -/

/-- Add of an element to the set under `k` (`ormap_set_add`): the add of
the add-wins set at the key `(k, e)`. Membership is `DotStore.has s (k, e)`
(`awset_contains` on the packed key). -/
def setAdd (s : DotStore (κ × ν)) (k : κ) (e : ν) (dot : Dot) : DotStore (κ × ν) :=
  DotStore.add s (k, e) dot

/-- An element added concurrently with the removal of its key survives,
and the key then holds that element only. -/
theorem set_update_wins (s : DotStore (κ × ν)) (hs : s.Valid) (k : κ) (e : ν) (dot : Dot)
    (fresh : ¬ s.ctx dot) (e' : ν) (d : Dot) :
    (DotStore.join (setAdd s k e dot) (remove s k)).entries ((k, e'), d) ↔ e' = e ∧ d = dot :=
  update_survives s hs (· = (k, e)) k e dot fresh e' d

/-! ### The counter-valued map

The causal counter under a key: one entry per actor, holding that actor's
accumulated count. The embedded value is the pair `(actor, count)`; the Oak
code keeps the count in the key and reads the actor off the entry's dot. -/

/-- The entries of `actor` under `k`: what an increment by `actor`
replaces. -/
def ownOf (k : κ) (actor : Nat) : κ × (Nat × Nat) → Prop := fun e => e.1 = k ∧ e.2.1 = actor

/-- Increment (`ormap_counter_inc`): the actor's observed entry of the key
is replaced by one entry holding `total`, its earlier count plus the
amount. -/
def counterInc (s : DotStore (κ × (Nat × Nat))) (k : κ) (actor total : Nat) (dot : Dot) :
    DotStore (κ × (Nat × Nat)) :=
  DotStore.assign s (ownOf k actor) (k, (actor, total)) dot

/-- `n` is the value of the counter under `k` (`ormap_counter_value`): the
entries of the key, listed without repetition, hold counts that sum to
`n`. -/
def CounterValue (s : DotStore (κ × (Nat × Nat))) (k : κ) (n : Nat) : Prop :=
  ∃ l : List ((Nat × Nat) × Dot),
    l.Nodup ∧ (∀ x, x ∈ l ↔ s.entries ((k, x.1), x.2)) ∧ (l.map (fun x => x.1.2)).sum = n

/-- **Delta law for the increment.** -/
theorem counterInc_eq_join_delta (s : DotStore (κ × (Nat × Nat))) (hs : s.Valid) (k : κ)
    (actor total : Nat) (dot : Dot) (fresh : ¬ s.ctx dot) :
    DotStore.join s (DotStore.assignDelta s (ownOf k actor) (k, (actor, total)) dot) =
      counterInc s k actor total dot :=
  DotStore.assign_eq_join_delta s hs (ownOf k actor) (k, (actor, total)) dot fresh

/-- After an increment the actor holds exactly one entry of the key. -/
theorem counterInc_single (s : DotStore (κ × (Nat × Nat))) (k : κ) (actor total c : Nat) (dot d : Dot) :
    (counterInc s k actor total dot).entries ((k, (actor, c)), d) ↔ c = total ∧ d = dot := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2, (Prod.mk.inj h).2⟩
    · exact absurd ⟨rfl, rfl⟩ h
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

/-- After a removal the value is zero. -/
theorem counter_remove_value (s : DotStore (κ × (Nat × Nat))) (k : κ) : CounterValue (remove s k) k 0 :=
  ⟨[], List.nodup_nil, fun _ => ⟨fun h => (List.not_mem_nil h).elim, fun h => absurd rfl h.2⟩, rfl⟩

/-- **The counter after a concurrent increment and removal.** From one
valid state, replica A increments the counter under `k` (its new entry
holds `total`) with a fresh dot while replica B removes `k`. After the
merge, in either order, the value is `total`, the increment's
contribution: every contribution the remover observed is reset, and the
incrementer's new entry, which the remover had not observed, survives. -/
theorem counter_update_wins (s : DotStore (κ × (Nat × Nat))) (hs : s.Valid) (k : κ) (actor total : Nat)
    (dot : Dot) (fresh : ¬ s.ctx dot) :
    CounterValue (DotStore.join (counterInc s k actor total dot) (remove s k)) k total ∧
      CounterValue (DotStore.join (remove s k) (counterInc s k actor total dot)) k total := by
  have h : CounterValue (DotStore.join (counterInc s k actor total dot) (remove s k)) k total := by
    refine ⟨[((actor, total), dot)], by simp, fun x => ?_, rfl⟩
    rw [List.mem_singleton]
    exact Iff.trans Prod.ext_iff
      (update_survives s hs (ownOf k actor) k (actor, total) dot fresh x.1 x.2).symm
  exact ⟨h, by rw [DotStore.join_comm]; exact h⟩

end OrMap

end Oak.Stdlib.Crdt
