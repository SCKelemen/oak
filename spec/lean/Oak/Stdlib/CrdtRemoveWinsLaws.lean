import Oak.Stdlib.CrdtDotsLaws

/-!
# Oak.Stdlib.CrdtRemoveWinsLaws — the remove-wins set of `crdt`, as a model

An abstract, hand-written model of the remove-wins observed-remove set of
`stdlib/crdt_dots.oak` (`rwset_*`), following Almeida, Shoker and Baquero,
"Delta State Replicated Data Types" (2018), section 7, figure 16 (`RWSet`,
`Causal⟨DotMap⟨E, DotMap⟨B, DotSet⟩⟩⟩`), flattened onto the dot store of
`CrdtDotsLaws.lean`: the key of an entry is a pair `(element, polarity)`,
`true` for an add event and `false` for a remove event. The Oak code packs
the pair into one word, `2 * element + polarity`; nothing here mentions
that packing or the extracted loops. The Oak code is related to this model
by `compiler/e2e_stdlib_crdt_rwset_test.go`, whose Go model is these
definitions (`assign` over both keys of the element, the dot-store `join`)
compared with the compiled package after every operation.

Nothing new is needed for convergence: the state is a `DotStore`, the merge
is `DotStore.join`, so strong eventual consistency is `DotStore.lattice`'s
(`rw_converges`). Proved here, for the model:

* add and remove are `assign`, so each equals the join of the state with
  its delta (`rwAdd_eq_join_delta`, `rwRemove_eq_join_delta`), is
  inflationary and keeps states valid;
* **remove-wins**: an add and a remove of one element, performed
  concurrently from one state, merge in either order to a state without the
  element (`remove_wins`); more generally a remove survives the merge with
  any replica that has not observed it (`rwRemove_survives`);
* an add that has observed the removes restores the element, and stays
  after merging with the states it observed (`add_restores`,
  `add_after_remove_restores`);
* other elements are untouched by an add, by a remove, and by the merge of
  a concurrent add and remove (`rwAdd_frame`, `rwRemove_frame`,
  `concurrent_frame`).
-/

namespace Oak.Stdlib.Crdt

namespace DotStore

variable {κ : Type}

/-- Both keys of the element: what an add or a remove of it replaces. -/
def rwDrop (e : κ) : κ × Bool → Prop := fun k => k.1 = e

/-- Add: the element's observed entries of either polarity are replaced by
one add entry (`rwset_add`). -/
def rwAdd (s : DotStore (κ × Bool)) (e : κ) (dot : Dot) : DotStore (κ × Bool) :=
  assign s (rwDrop e) (e, true) dot

/-- Remove: the element's observed entries of either polarity are replaced
by one remove entry (`rwset_remove`). -/
def rwRemove (s : DotStore (κ × Bool)) (e : κ) (dot : Dot) : DotStore (κ × Bool) :=
  assign s (rwDrop e) (e, false) dot

/-- Membership (`rwset_contains`; `elements` of figure 16): an add of the
element survives and no remove of it does. -/
def rwHas (s : DotStore (κ × Bool)) (e : κ) : Prop := s.has (e, true) ∧ ¬ s.has (e, false)

/-! ## Deltas, order, validity: instances of the dot-store laws -/

/-- **Delta law for add.** -/
theorem rwAdd_eq_join_delta (s : DotStore (κ × Bool)) (hs : s.Valid) (e : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : join s (assignDelta s (rwDrop e) (e, true) dot) = rwAdd s e dot :=
  assign_eq_join_delta s hs (rwDrop e) (e, true) dot fresh

/-- **Delta law for remove.** A remove is an event with a dot of its own,
so its delta carries an entry, unlike the remove of the add-wins set. -/
theorem rwRemove_eq_join_delta (s : DotStore (κ × Bool)) (hs : s.Valid) (e : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : join s (assignDelta s (rwDrop e) (e, false) dot) = rwRemove s e dot :=
  assign_eq_join_delta s hs (rwDrop e) (e, false) dot fresh

theorem rwAdd_inflationary (s : DotStore (κ × Bool)) (hs : s.Valid) (e : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : (lattice (κ × Bool)).le s (rwAdd s e dot) :=
  assign_inflationary s hs (rwDrop e) (e, true) dot fresh

theorem rwRemove_inflationary (s : DotStore (κ × Bool)) (hs : s.Valid) (e : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : (lattice (κ × Bool)).le s (rwRemove s e dot) :=
  assign_inflationary s hs (rwDrop e) (e, false) dot fresh

theorem rwAdd_valid (s : DotStore (κ × Bool)) (hs : s.Valid) (e : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : (rwAdd s e dot).Valid :=
  assign_valid s hs (rwDrop e) (e, true) dot fresh

theorem rwRemove_valid (s : DotStore (κ × Bool)) (hs : s.Valid) (e : κ) (dot : Dot)
    (fresh : ¬ s.ctx dot) : (rwRemove s e dot).Valid :=
  assign_valid s hs (rwDrop e) (e, false) dot fresh

/-- Convergence of the remove-wins set is the dot store's: the same states
under the same join. -/
theorem rw_converges (s : DotStore (κ × Bool)) (first second : List (DotStore (κ × Bool)))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (lattice (κ × Bool)).apply s first = (lattice (κ × Bool)).apply s second :=
  (lattice (κ × Bool)).converges s first second same

/-! ## The mutators at one replica -/

/-- After an add the element is present, whatever was there before. -/
theorem rwAdd_has (s : DotStore (κ × Bool)) (e : κ) (dot : Dot) : rwHas (rwAdd s e dot) e := by
  refine ⟨⟨dot, Or.inl rfl⟩, ?_⟩
  rintro ⟨d, h | ⟨_, h⟩⟩
  · exact Bool.noConfusion (Prod.mk.inj (Prod.mk.inj h).1).2
  · exact h rfl

/-- After a remove the element is absent. -/
theorem rwRemove_not_has (s : DotStore (κ × Bool)) (e : κ) (dot : Dot) : ¬ rwHas (rwRemove s e dot) e :=
  fun h => h.2 ⟨dot, Or.inl rfl⟩

/-- The entries of other elements are untouched by an event of `e`. -/
theorem assign_other (s : DotStore (κ × Bool)) (e : κ) (b : Bool) (dot : Dot) (k : κ × Bool) (d : Dot)
    (hne : k.1 ≠ e) : (assign s (rwDrop e) (e, b) dot).entries (k, d) ↔ s.entries (k, d) := by
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact absurd (congrArg Prod.fst (Prod.mk.inj h).1) hne
    · exact h
  · exact fun h => Or.inr ⟨h, hne⟩

/-- Other elements are untouched by an add or a remove. -/
theorem rwAdd_frame (s : DotStore (κ × Bool)) (e other : κ) (dot : Dot) (hne : other ≠ e) :
    rwHas (rwAdd s e dot) other ↔ rwHas s other := by
  simp only [rwHas, has, rwAdd, assign_other s e true dot (other, _) _ hne]

theorem rwRemove_frame (s : DotStore (κ × Bool)) (e other : κ) (dot : Dot) (hne : other ≠ e) :
    rwHas (rwRemove s e dot) other ↔ rwHas s other := by
  simp only [rwHas, has, rwRemove, assign_other s e false dot (other, _) _ hne]

/-! ## Remove-wins -/

/-- A remove survives the merge with any replica that has not observed its
dot, so the element is absent from the merge. -/
theorem rwRemove_survives (a b : DotStore (κ × Bool)) (e : κ) (dot : Dot)
    (ha : a.entries ((e, false), dot)) (unseen : ¬ b.ctx dot) : ¬ rwHas (join a b) e :=
  fun h => h.2 ⟨dot, Or.inr (Or.inl ⟨ha, unseen⟩)⟩

/-- **Remove-wins over a concurrent add.** From one state `s`, replica A
adds `e` under the dot `da` while replica B removes `e` under a different
dot `dr` that `s` has not observed; after the merge, in either order, `e`
is not in the set. -/
theorem remove_wins (s : DotStore (κ × Bool)) (e : κ) (da dr : Dot) (distinct : dr ≠ da)
    (fresh : ¬ s.ctx dr) :
    ¬ rwHas (join (rwAdd s e da) (rwRemove s e dr)) e ∧
      ¬ rwHas (join (rwRemove s e dr) (rwAdd s e da)) e := by
  have h : ¬ rwHas (join (rwRemove s e dr) (rwAdd s e da)) e :=
    rwRemove_survives (rwRemove s e dr) (rwAdd s e da) e dr (Or.inl rfl)
      (fun hc => hc.elim distinct fresh)
  exact ⟨by rw [join_comm]; exact h, h⟩

/-- **An add that has observed the removes restores the element.** The add
is performed, under a dot the replica `r` has not observed, at a state `m`
whose context holds every remove of `e` that `r` holds; the element is in
the merge of the result with `r`, in either order. -/
theorem add_restores (m r : DotStore (κ × Bool)) (e : κ) (d : Dot)
    (observed : ∀ x, r.entries ((e, false), x) → m.ctx x) (unseen : ¬ r.ctx d) :
    rwHas (join (rwAdd m e d) r) e ∧ rwHas (join r (rwAdd m e d)) e := by
  have h : rwHas (join (rwAdd m e d) r) e := by
    refine ⟨⟨d, Or.inr (Or.inl ⟨Or.inl rfl, unseen⟩)⟩, ?_⟩
    have none : ∀ x, ¬ (rwAdd m e d).entries ((e, false), x) := by
      rintro x (h | ⟨_, h⟩)
      · exact Bool.noConfusion (Prod.mk.inj (Prod.mk.inj h).1).2
      · exact h rfl
    rintro ⟨x, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hn⟩⟩
    · exact none x h
    · exact none x h
    · exact hn (Or.inr (observed x h))
  exact ⟨h, by rw [join_comm]; exact h⟩

/-- **The later add wins over the remove it observed.** Continuing
`remove_wins`: at the merge of the concurrent add and remove, where the
element is absent, an add under a fresh dot `d` restores it, and it stays
present after merging with the remover's state again, in either order: a
remove that the add has observed does not come back. -/
theorem add_after_remove_restores (s : DotStore (κ × Bool)) (e : κ) (da dr d : Dot)
    (hd : ¬ s.ctx d) (hdr : d ≠ dr) :
    rwHas (rwAdd (join (rwAdd s e da) (rwRemove s e dr)) e d) e ∧
      rwHas (join (rwAdd (join (rwAdd s e da) (rwRemove s e dr)) e d) (rwRemove s e dr)) e ∧
      rwHas (join (rwRemove s e dr) (rwAdd (join (rwAdd s e da) (rwRemove s e dr)) e d)) e := by
  have h := add_restores (join (rwAdd s e da) (rwRemove s e dr)) (rwRemove s e dr) e d
    (by
      rintro x (h | ⟨_, h⟩)
      · exact Or.inr (Or.inl (Prod.mk.inj h).2)
      · exact absurd rfl h)
    (fun hc => hc.elim hdr hd)
  exact ⟨rwAdd_has _ e d, h.1, h.2⟩

/-- **Frame of the concurrent merge.** Merging a concurrent add and remove
of `e` leaves the entries of every other element as they were. -/
theorem concurrent_entries (s : DotStore (κ × Bool)) (e : κ)
    (da dr : Dot) (k : κ × Bool) (x : Dot) (hne : k.1 ≠ e) :
    (join (rwAdd s e da) (rwRemove s e dr)).entries (k, x) ↔ s.entries (k, x) := by
  simp only [join, rwAdd, rwRemove, assign_other s e _ _ k x hne]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · exact fun h => Or.inl ⟨h, h⟩

theorem concurrent_frame (s : DotStore (κ × Bool)) (e other : κ)
    (da dr : Dot) (hne : other ≠ e) :
    rwHas (join (rwAdd s e da) (rwRemove s e dr)) other ↔ rwHas s other := by
  simp only [rwHas, has, concurrent_entries s e da dr (other, _) _ hne]

end DotStore

end Oak.Stdlib.Crdt
