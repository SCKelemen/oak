import Oak.Stdlib.CrdtLattice

/-!
# Oak.Stdlib.CrdtSetLaws — the sorted sets of the `crdt` package, as models

Hand-written models of the G-Set, the 2P-Set and the LWW-Element-Set of
`stdlib/crdt.oak` (Shapiro et al. 2011, sections 3.3.1 to 3.3.3) with their
lattice laws, and the canonical-representation theorem behind the package's
sorted layouts. Nothing here mentions the extracted loops:
`CrdtMergeRefinement.lean` proves that the extracted `gset_merge` and
`lwwset_merge` compute these models' joins, for every input. The in-place
mutators are related to the models by the differential tests of
`compiler/e2e_stdlib_crdt_basic_test.go`, which compare every operation of
generated traces with a Go model of the same definitions.

* `Sorted.ext`: two lists that are strictly sorted by one strict order and
  have the same members are equal. Every layout of the package is a strictly
  sorted array (`gset_valid`, `lwwset_valid`, `dots_valid`), so replicas
  holding the same abstract state hold the same words.
* G-Set: sets under union; add is the join with a singleton; membership is
  monotone.
* 2P-Set: a pair of G-Sets; a removed element never returns.
* LWW-Element-Set: per element the greatest add and remove timestamps; the
  add bias on ties; a merge keeps the latest decision.
-/

namespace Oak.Stdlib.Crdt

/-! ## Canonical representation -/

namespace Sorted

variable {α : Type} (r : α → α → Prop)

/-- **Canonical representation.** Lists strictly sorted by a strict order
are determined by their members: equal abstract sets have equal storage. -/
theorem ext (irrefl : ∀ a, ¬ r a a) (trans : ∀ a b c, r a b → r b c → r a c) :
    ∀ (first second : List α), first.Pairwise r → second.Pairwise r →
      (∀ x, x ∈ first ↔ x ∈ second) → first = second := by
  intro first
  induction first with
  | nil =>
    intro second _ _ same
    cases second with
    | nil => rfl
    | cons b rest => exact absurd ((same b).mpr List.mem_cons_self) (by simp)
  | cons a rest ih =>
    intro second hfirst hsecond same
    cases second with
    | nil => exact absurd ((same a).mp List.mem_cons_self) (by simp)
    | cons b rest' =>
      have ha := List.pairwise_cons.mp hfirst
      have hb := List.pairwise_cons.mp hsecond
      have hab : a = b := by
        rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with h | h
        · exact h
        · rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with h' | h'
          · exact h'.symm
          · exact absurd (trans a b a (ha.1 b h') (hb.1 a h)) (irrefl a)
      subst hab
      have htail : rest = rest' := by
        apply ih rest' ha.2 hb.2
        intro x
        constructor
        · intro hx
          rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem a hx)) with h | h
          · subst h; exact absurd (ha.1 x hx) (irrefl x)
          · exact h
        · intro hx
          rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem a hx)) with h | h
          · subst h; exact absurd (hb.1 x hx) (irrefl x)
          · exact h
      rw [htail]

/-- The G-Set layout: strictly increasing words. -/
theorem ext_nat (first second : List Nat) (h₁ : first.Pairwise (· < ·)) (h₂ : second.Pairwise (· < ·))
    (same : ∀ x, x ∈ first ↔ x ∈ second) : first = second :=
  ext (· < ·) (fun a => Nat.lt_irrefl a) (fun _ _ _ => Nat.lt_trans) first second h₁ h₂ same

/-- The dot-store layout: entries `(key, dot)` strictly increasing by key
then dot. -/
def entryLess (x y : Nat × Nat) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

theorem ext_entries (first second : List (Nat × Nat)) (h₁ : first.Pairwise entryLess)
    (h₂ : second.Pairwise entryLess) (same : ∀ x, x ∈ first ↔ x ∈ second) : first = second :=
  ext entryLess (fun a h => by unfold entryLess at h; omega)
    (fun a b c hab hbc => by unfold entryLess at *; omega) first second h₁ h₂ same

/-- The LWW-Element-Set layout: records strictly increasing by key, so
with one record per key. -/
theorem ext_keyed {β : Type} (first second : List (Nat × β))
    (h₁ : first.Pairwise (fun x y => x.1 < y.1)) (h₂ : second.Pairwise (fun x y => x.1 < y.1))
    (same : ∀ x, x ∈ first ↔ x ∈ second) : first = second :=
  ext (fun x y => x.1 < y.1) (fun a => Nat.lt_irrefl a.1) (fun _ _ _ => Nat.lt_trans) first second h₁ h₂ same

end Sorted

/-! ## Compact causal contexts are canonical -/

/-- A causal context in the package's representation: per actor the length
of the contiguous prefix, plus a cloud of further dots `(actor, seq)`. -/
structure Context where
  vector : Nat → Nat
  cloud : Nat × Nat → Prop

namespace Context

/-- The dots a context contains (sequence numbers start at 1). -/
def has (c : Context) (d : Nat × Nat) : Prop := 1 ≤ d.2 ∧ (d.2 ≤ c.vector d.1 ∨ c.cloud d)

/-- Compact: no cloud dot is covered by or adjacent to the vector — what
`ctx_compact` and `ctx_add` restore and `dots_valid` checks. -/
def Compact (c : Context) : Prop := ∀ d, c.cloud d → c.vector d.1 + 1 < d.2

/-- **Compact contexts are canonical**: two compact contexts containing the
same dots have the same vector and the same cloud. -/
theorem compact_ext (a b : Context) (ha : a.Compact) (hb : b.Compact)
    (same : ∀ d, a.has d ↔ b.has d) : a.vector = b.vector ∧ ∀ d, a.cloud d ↔ b.cloud d := by
  have hle : ∀ (x y : Context), x.Compact → y.Compact → (∀ d, x.has d ↔ y.has d) →
      ∀ actor, x.vector actor ≤ y.vector actor := by
    intro x y _ hy hsame actor
    apply Nat.le_of_not_lt
    intro hlt
    have hx : x.has (actor, y.vector actor + 1) := ⟨by simp, Or.inl (by simp; omega)⟩
    rcases ((hsame _).mp hx).2 with h | h
    · have h' : y.vector actor + 1 ≤ y.vector actor := h
      omega
    · have := hy _ h; simp at this
  have hvec : a.vector = b.vector :=
    funext fun actor => Nat.le_antisymm (hle a b ha hb same actor) (hle b a hb ha (fun d => (same d).symm) actor)
  refine ⟨hvec, ?_⟩
  have hcloud : ∀ (x y : Context), x.Compact → x.vector = y.vector → (∀ d, x.has d ↔ y.has d) →
      ∀ d, x.cloud d → y.cloud d := by
    intro x y hx hv hsame d hd
    have hgap := hx d hd
    rcases ((hsame d).mp ⟨by omega, Or.inr hd⟩).2 with h | h
    · rw [← hv] at h; omega
    · exact h
  intro d
  exact ⟨hcloud a b ha hvec same d, hcloud b a hb hvec.symm (fun d => (same d).symm) d⟩

end Context

/-! ## G-Set -/

/-- Sets under union. -/
def setLattice (α : Type) : Semilattice (α → Prop) where
  join := fun a b x => a x ∨ b x
  comm := fun _ _ => funext fun _ => propext Or.comm
  assoc := fun _ _ _ => funext fun _ => propext or_assoc
  idem := fun _ => funext fun _ => or_self _

/-- The delta of an add: the singleton. -/
def single {α : Type} (e : α) : α → Prop := fun x => x = e

/-- Membership is monotone: a merge never loses an element. -/
theorem gset_mono {α : Type} (a b : α → Prop) (x : α) (h : a x) : (setLattice α).join a b x := Or.inl h

/-- After an add the element is a member, and the add is inflationary. -/
theorem gset_add_member {α : Type} (s : α → Prop) (e : α) : (setLattice α).join s (single e) e :=
  Or.inr rfl

theorem gset_add_inflationary {α : Type} (s : α → Prop) (e : α) :
    (setLattice α).le s ((setLattice α).join s (single e)) :=
  (setLattice α).le_join_left s (single e)

/-! ## 2P-Set -/

/-- A 2P-Set: the added set and the removed set. -/
def twoPhaseLattice (α : Type) : Semilattice ((α → Prop) × (α → Prop)) :=
  Semilattice.prod (setLattice α) (setLattice α)

/-- Present: added and not removed (`twopset_contains`). -/
def twoPhaseHas {α : Type} (s : (α → Prop) × (α → Prop)) (x : α) : Prop := s.1 x ∧ ¬ s.2 x

/-- **A removed element never returns**, whatever is merged in later. -/
theorem twoPhase_removed_stays {α : Type} (s t : (α → Prop) × (α → Prop)) (x : α) (h : s.2 x) :
    ¬ twoPhaseHas ((twoPhaseLattice α).join s t) x := fun hx => hx.2 (Or.inl h)

/-- An element present after a merge was added on one side and removed on
neither. -/
theorem twoPhase_join_has {α : Type} (s t : (α → Prop) × (α → Prop)) (x : α) :
    twoPhaseHas ((twoPhaseLattice α).join s t) x ↔ (s.1 x ∨ t.1 x) ∧ ¬ s.2 x ∧ ¬ t.2 x := by
  show ((s.1 x ∨ t.1 x) ∧ ¬ (s.2 x ∨ t.2 x)) ↔ _
  rw [not_or]

/-! ## LWW-Element-Set -/

/-- Per element the greatest add timestamp and the greatest remove
timestamp; zero is "never". -/
def lwwSetLattice (α : Type) : Semilattice (α → Nat × Nat) :=
  Semilattice.pi α (Semilattice.prod Semilattice.natMax Semilattice.natMax)

/-- Present: added, and the add is not older than the remove
(`lwwset_contains`): ties are biased toward add. -/
def lwwSetHas {α : Type} (s : α → Nat × Nat) (x : α) : Prop := (s x).1 ≠ 0 ∧ (s x).2 ≤ (s x).1

/-- The delta of an add or a remove at timestamp `ts`. -/
def lwwAddDelta {α : Type} [DecidableEq α] (e : α) (ts : Nat) : α → Nat × Nat :=
  fun x => if x = e then (ts, 0) else (0, 0)

def lwwRemoveDelta {α : Type} [DecidableEq α] (e : α) (ts : Nat) : α → Nat × Nat :=
  fun x => if x = e then (0, ts) else (0, 0)

/-- A merge keeps, per element, the latest add and the latest remove. -/
theorem lwwSet_join_apply {α : Type} (s t : α → Nat × Nat) (x : α) :
    (lwwSetLattice α).join s t x = (max (s x).1 (t x).1, max (s x).2 (t x).2) := rfl

/-- An add stamped at or above every remove seen makes the element present:
the add bias. -/
theorem lwwSet_add_wins {α : Type} [DecidableEq α] (s : α → Nat × Nat) (e : α) (ts : Nat)
    (hts : ts ≠ 0) (h : (s e).2 ≤ ts) : lwwSetHas ((lwwSetLattice α).join s (lwwAddDelta e ts)) e := by
  unfold lwwSetHas
  rw [lwwSet_join_apply]
  simp only [lwwAddDelta, ↓reduceIte]
  constructor <;> omega

/-- A remove stamped strictly above every add seen makes the element
absent. -/
theorem lwwSet_remove_wins {α : Type} [DecidableEq α] (s : α → Nat × Nat) (e : α) (ts : Nat)
    (h : (s e).1 < ts) : ¬ lwwSetHas ((lwwSetLattice α).join s (lwwRemoveDelta e ts)) e := by
  unfold lwwSetHas
  rw [lwwSet_join_apply]
  simp only [lwwRemoveDelta, ↓reduceIte]
  omega

/-- An operation on one element leaves every other element as it was. -/
theorem lwwSet_add_frame {α : Type} [DecidableEq α] (s : α → Nat × Nat) (e x : α) (ts : Nat)
    (hx : x ≠ e) : (lwwSetLattice α).join s (lwwAddDelta e ts) x = s x := by
  rw [lwwSet_join_apply]
  simp [lwwAddDelta, hx]

end Oak.Stdlib.Crdt
