import Oak.Stdlib.CrdtMergeRefinement

/-!
# Oak.Stdlib.CrdtMutatorRefinement — validity checks and set mutators

Continues `CrdtMergeRefinement.lean` over the same extraction
(`CrdtExtracted.lean`), for every input, by induction over the fuel of each
extracted loop.

**The validity checks decide validity.** `gset_valid_spec`,
`lwwset_valid_spec` and `dots_valid_spec`: for span lengths below `2 ^ 32`
and fuel above the lengths, the extracted checker returns `true` exactly
when `GSetValid`, `LwwValid`, and `DotsChecked` hold. `DotsChecked` is
`DotsValid` together with `DotsObserved` — every entry's dot has a non-zero
sequence number, an actor of the vector, and is in the context — the clause
`DotsValid` leaves out; the join preserves it (`dotsJoinState_checked`). So
the merge theorems hold with the code's own check as the hypothesis:
`gset_merge_checked`, `lwwset_merge_checked`, `dots_merge_checked`.

**The sorted-set mutators refine their models.** `gset_add_spec` and
`lwwset_touch_spec` (`lwwset_add` and `lwwset_remove` are `lwwset_touch`,
`lwwset_add_eq`, `lwwset_remove_eq`) state every outcome: the element or
key is already held (for the G-Set nothing changes; for the LWW set the
later timestamp is stored in place), there is no room (`Err(.Full)`, nothing
written), or the new word or record is inserted in order (`Ok(count + 1)`).
In each successful case the live prefix is the *merge function* applied to
the old set and the one-element delta — `gsetUnion pre [key]`,
`lwwUnion pre [lwwDelta key ts remove]` — and the storage past it is
untouched; `gset_add_shape`, `lwwset_touch_shape`, `lwwset_touch_invalid`
cover the refused calls. With the merge refinements this is the
delta-mutator law: the result denotes the join of the old state with the
model's delta (`gset_add_refines`, `lwwset_add_refines`,
`lwwset_remove_refines`), and over the extraction a successful merge of the
old set with the delta leaves the same live storage as the mutator
(`gset_add_eq_merge_delta`, `lwwset_touch_eq_merge_delta`).

Not here: `ctx_add` (in `CrdtDotsMutatorRefinement.lean`), `dots_assign`
and `dots_clear` (in `CrdtDotsAssignRefinement.lean`), and
`dots_apply_delta`.
-/

namespace Oak.Stdlib.Crdt.MutatorRefinement

open Oak.Stdlib.Crdt.MergeRefinement

/-! ## Sorted prefixes, by index -/

theorem getD_getElem {α : Type} (xs : Array α) (p : Nat) (d : α) (h : p < xs.size) :
    xs.getD p d = xs[p] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

/-- A list whose neighbors are related by a transitive relation is pairwise
related. -/
theorem pairwise_of_adjacent {α : Type} (r : α → α → Prop) (trans : ∀ a b c, r a b → r b c → r a c) :
    ∀ (l : List α), (∀ p (hp : p + 1 < l.length), r l[p] l[p + 1]) → l.Pairwise r := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a l ih =>
    intro h
    have ihp := ih (fun p hp => by
      have := h (p + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at this
      exact this)
    refine List.pairwise_cons.mpr ⟨?_, ihp⟩
    cases l with
    | nil => intro z hz; cases hz
    | cons b l' =>
      have hab : r a b := by simpa using h 0 (by simp)
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]; exact hab
      · exact trans a b z hab ((List.pairwise_cons.mp ihp).1 z hz)

/-- The first `n` elements of an array are pairwise related by a transitive
relation exactly when each is related to the next. -/
theorem take_pairwise_iff {α : Type} (r : α → α → Prop) (trans : ∀ a b c, r a b → r b c → r a c)
    (xs : Array α) (d : α) (n : Nat) (hn : n ≤ xs.size) :
    (xs.toList.take n).Pairwise r ↔
      ∀ p, 1 ≤ p → p < n → r (xs.getD (p - 1) d) (xs.getD p d) := by
  constructor
  · intro h p hp1 hpn
    have := List.pairwise_iff_getElem.mp h (p - 1) p (by simp; omega) (by simp; omega) (by omega)
    rw [getD_getElem xs (p - 1) d (by omega), getD_getElem xs p d (by omega)]
    simpa using this
  · intro h
    apply pairwise_of_adjacent r trans
    intro p hp
    have hp' : p + 1 < n := by simp at hp; omega
    have := h (p + 1) (by omega) hp'
    rw [getD_getElem xs _ d (by omega), getD_getElem xs (p + 1) d (by omega)] at this
    simpa using this

theorem pairwise_iff_adj {α : Type} (r : α → α → Prop) (trans : ∀ a b c, r a b → r b c → r a c)
    (xs : Array α) (d : α) :
    xs.toList.Pairwise r ↔ ∀ p, 1 ≤ p → p < xs.size → r (xs.getD (p - 1) d) (xs.getD p d) := by
  have := take_pairwise_iff r trans xs d xs.size (Nat.le_refl _)
  rwa [show xs.toList.take xs.size = xs.toList by rw [← Array.length_toList, List.take_length]] at this

theorem toNat_pred (i : UInt32) (h : 1 ≤ i.toNat) : (i - 1).toNat = i.toNat - 1 := by
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact h)]
  rfl

/-! ## The validity checks decide validity -/

theorem gset_valid_loop (items : Array UInt64) (hs : items.size < 2 ^ 32) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), 1 ≤ i.toNat → items.size - i.toNat < fuel →
    ∃ ok' i', gset_valid.loop1 items ok i fuel = some (ok', i') ∧
      (ok' = true ↔ ok = true ∧
        ∀ p, i.toNat ≤ p → p < items.size → items.getD (p - 1) 0 < items.getD p 0) := by
  induction fuel with
  | zero => intro ok i _ hf; omega
  | succ fuel ih =>
    intro ok i hi hf
    unfold gset_valid.loop1
    by_cases hc : ok = true ∧ i.toNat < items.size
    · obtain ⟨hok, hlt⟩ := hc
      have hc1 : decide (i < items.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff items hs i).mpr hlt)
      simp only [hok, hc1, Bool.and_self, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨ok', i', heq, hiff⟩ := ih (decide (items.getD (i - 1).toNat 0 < items.getD i.toNat 0))
        (i + 1) (by omega) (by omega)
      refine ⟨ok', i', heq, ?_⟩
      rw [hiff, hi1, decide_eq_true_eq, toNat_pred i hi]
      constructor
      · rintro ⟨h0, h⟩
        refine ⟨trivial, fun p hp hps => ?_⟩
        by_cases hpi : p = i.toNat
        · rw [hpi]; exact h0
        · exact h p (by omega) hps
      · rintro ⟨_, h⟩
        exact ⟨h i.toNat (Nat.le_refl _) hlt, fun p hp hps => h p (by omega) hps⟩
    · have hc' : (ok && decide (i < items.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, lt_size_iff items hs]
        cases ok
        · exact Or.inl rfl
        · exact Or.inr (fun h => hc ⟨rfl, h⟩)
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨ok, i, rfl, ?_⟩
      constructor
      · intro h
        exact ⟨h, fun p hp hps => absurd ⟨h, by omega⟩ hc⟩
      · exact fun h => h.1

/-- **`gset_valid` decides `GSetValid`.** -/
theorem gset_valid_spec (items : Array UInt64) (hs : items.size < 2 ^ 32) (fuel : Nat)
    (hf : items.size < fuel) :
    ∃ ok, gset_valid items fuel = some ok ∧ (ok = true ↔ GSetValid items.toList) := by
  obtain ⟨ok', i', heq, hiff⟩ := gset_valid_loop items hs fuel true 1 (by decide)
    (by have : (1 : UInt32).toNat = 1 := rfl; omega)
  refine ⟨ok', ?_, ?_⟩
  · unfold gset_valid
    simp only [Option.bind_eq_bind, heq, Option.bind_some]
    rfl
  · rw [hiff]
    unfold GSetValid
    rw [pairwise_iff_adj (· < ·) (fun _ _ _ => UInt64.lt_trans) items 0]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    simp only [h1, true_and]

theorem gset_valid_true (items : Array UInt64) (hs : items.size < 2 ^ 32) (fuel : Nat)
    (hf : items.size < fuel) (h : gset_valid items fuel = some true) : GSetValid items.toList := by
  obtain ⟨ok, heq, hiff⟩ := gset_valid_spec items hs fuel hf
  rw [heq] at h
  exact hiff.mp (Option.some.inj h)

theorem lwwset_valid_loop (items : Array LwwElem) (hs : items.size < 2 ^ 32) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), items.size - i.toNat < fuel →
    ∃ ok' i', lwwset_valid.loop1 items ok i fuel = some (ok', i') ∧
      (ok' = true ↔ ok = true ∧ ∀ p, i.toNat ≤ p → p < items.size →
        ((items.getD p default).add ≠ 0 ∨ (items.getD p default).rm ≠ 0) ∧
        (1 ≤ p → (items.getD (p - 1) default).key < (items.getD p default).key)) := by
  induction fuel with
  | zero => intro ok i hf; omega
  | succ fuel ih =>
    intro ok i hf
    unfold lwwset_valid.loop1
    by_cases hc : ok = true ∧ i.toNat < items.size
    · obtain ⟨hok, hlt⟩ := hc
      have hc1 : decide (i < items.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff items hs i).mpr hlt)
      simp only [hok, hc1, Bool.and_self, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨ok', i', heq, hiff⟩ := ih _ (i + 1) (by omega)
      refine ⟨ok', i', heq, ?_⟩
      rw [hiff, hi1]
      have hstep : ((((items.getD i.toNat default).add != 0) || ((items.getD i.toNat default).rm != 0)) &&
          ((i == 0) || decide ((items.getD (i - 1).toNat default).key < (items.getD i.toNat default).key))) = true ↔
          ((items.getD i.toNat default).add ≠ 0 ∨ (items.getD i.toNat default).rm ≠ 0) ∧
          (1 ≤ i.toNat → (items.getD (i.toNat - 1) default).key < (items.getD i.toNat default).key) := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq]
        by_cases hz : i = 0
        · subst hz
          have h0 : (0 : UInt32).toNat = 0 := rfl
          simp only [true_or, and_true]
          constructor
          · intro h; exact ⟨h, fun h1 => by omega⟩
          · exact fun h => h.1
        · have hpos : 1 ≤ i.toNat := by
            apply Nat.pos_of_ne_zero
            intro h0; exact hz (UInt32.toNat.inj h0)
          simp only [hz, false_or, toNat_pred i hpos]
          constructor
          · intro h; exact ⟨h.1, fun _ => h.2⟩
          · intro h; exact ⟨h.1, h.2 hpos⟩
      rw [hstep]
      constructor
      · rintro ⟨h0, h⟩
        refine ⟨trivial, fun p hp hps => ?_⟩
        by_cases hpi : p = i.toNat
        · rw [hpi]; exact h0
        · exact h p (by omega) hps
      · rintro ⟨_, h⟩
        exact ⟨h i.toNat (Nat.le_refl _) hlt, fun p hp hps => h p (by omega) hps⟩
    · have hc' : (ok && decide (i < items.size.toUInt32)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, lt_size_iff items hs]
        cases ok
        · exact Or.inl rfl
        · exact Or.inr (fun h => hc ⟨rfl, h⟩)
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨ok, i, rfl, ?_⟩
      constructor
      · intro h
        exact ⟨h, fun p hp hps => absurd ⟨h, by omega⟩ hc⟩
      · exact fun h => h.1

theorem mem_iff_getD {α : Type} (xs : Array α) (d : α) (e : α) :
    e ∈ xs.toList ↔ ∃ p, p < xs.size ∧ xs.getD p d = e := by
  constructor
  · intro h
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem h
    have hp' : p < xs.size := by simpa using hp
    exact ⟨p, hp', by rw [getD_getElem xs p d hp']; simpa using hpe⟩
  · rintro ⟨p, hp, rfl⟩
    rw [getD_getElem xs p d hp]
    simp

/-- **`lwwset_valid` decides `LwwValid`.** -/
theorem lwwset_valid_spec (items : Array LwwElem) (hs : items.size < 2 ^ 32) (fuel : Nat)
    (hf : items.size < fuel) :
    ∃ ok, lwwset_valid items fuel = some ok ∧ (ok = true ↔ LwwValid items.toList) := by
  obtain ⟨ok', i', heq, hiff⟩ := lwwset_valid_loop items hs fuel true 0 (by simpa using hf)
  refine ⟨ok', ?_, ?_⟩
  · unfold lwwset_valid
    simp only [Option.bind_eq_bind, heq, Option.bind_some]
    rfl
  · rw [hiff]
    simp only [UInt32.toNat_zero, Nat.zero_le, true_and, forall_const]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [pairwise_iff_adj (fun x y : LwwElem => x.key < y.key) (fun _ _ _ => UInt64.lt_trans)
          items default]
        exact fun p hp hps => (h p hps).2 hp
      · intro e he
        obtain ⟨p, hp, rfl⟩ := (mem_iff_getD items default e).mp he
        exact (h p hp).1
    · intro h p hp
      refine ⟨h.live _ ((mem_iff_getD items default _).mpr ⟨p, hp, rfl⟩), fun hp1 => ?_⟩
      exact (pairwise_iff_adj (fun x y : LwwElem => x.key < y.key) (fun _ _ _ => UInt64.lt_trans)
        items default).mp h.sorted p hp1 hp

theorem lwwset_valid_true (items : Array LwwElem) (hs : items.size < 2 ^ 32) (fuel : Nat)
    (hf : items.size < fuel) (h : lwwset_valid items fuel = some true) : LwwValid items.toList := by
  obtain ⟨ok, heq, hiff⟩ := lwwset_valid_spec items hs fuel hf
  rw [heq] at h
  exact hiff.mp (Option.some.inj h)

/-- The clause of `dots_valid` that `DotsValid` leaves out: every entry's dot
has a non-zero sequence number, an actor of the vector, and is in the
context. -/
def DotsObserved (s : DotsState) : Prop :=
  ∀ e, e ∈ s.entries → dotSeq e.dot ≠ 0 ∧ (dotActor e.dot).toNat < s.vv.size ∧
    ctxHas s.vv s.cloud e.dot

/-- Everything `dots_valid` checks. -/
def DotsChecked (s : DotsState) : Prop := DotsValid s ∧ DotsObserved s

theorem first_or (i : UInt32) (b : Bool) : ((i == 0) || b) = true ↔ (1 ≤ i.toNat → b = true) := by
  by_cases hz : i = 0
  · subst hz
    have h0 : (0 : UInt32).toNat = 0 := rfl
    simp only [beq_self_eq_true, Bool.true_or, true_iff]
    intro h; omega
  · have hpos : 1 ≤ i.toNat := by
      apply Nat.pos_of_ne_zero
      intro h0; exact hz (UInt32.toNat.inj h0)
    have hb : (i == 0) = false := beq_false_of_ne hz
    simp only [hb, Bool.false_or]
    exact ⟨fun h _ => h, fun h => h hpos⟩

/-- The exit of a checking loop: nothing left to check, or already failed. -/
theorem check_exit {α : Type} (xs : Array α) (hs : xs.size < 2 ^ 32) (ok : Bool) (i : UInt32)
    (hc : ¬ (ok = true ∧ i.toNat < xs.size)) (C : Nat → Prop) :
    (ok && decide (i < xs.size.toUInt32)) = false ∧
      (ok = true ↔ ok = true ∧ ∀ p, i.toNat ≤ p → p < xs.size → C p) := by
  refine ⟨?_, fun h => ⟨h, fun p hp hps => absurd ⟨h, by omega⟩ hc⟩, fun h => h.1⟩
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, lt_size_iff xs hs]
  cases ok
  · exact Or.inl rfl
  · exact Or.inr (fun h => hc ⟨rfl, h⟩)

/-- One more index checked. -/
theorem check_step (n : Nat) (i : Nat) (hlt : i < n) (C : Nat → Prop) :
    (C i ∧ ∀ p, i + 1 ≤ p → p < n → C p) ↔ (True ∧ ∀ p, i ≤ p → p < n → C p) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨trivial, fun p hp hps => ?_⟩
    by_cases hpi : p = i
    · rw [hpi]; exact h0
    · exact h p (by omega) hps
  · rintro ⟨_, h⟩
    exact ⟨h i (Nat.le_refl _) hlt, fun p hp hps => h p (by omega) hps⟩

theorem dots_valid_loop1 (vv : Array UInt64) (hs : vv.size < 2 ^ 32) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), vv.size - i.toNat < fuel →
    ∃ ok' i', dots_valid.loop1 vv ok i fuel = some (ok', i') ∧
      (ok' = true ↔ ok = true ∧ ∀ p, i.toNat ≤ p → p < vv.size → vv.getD p 0 ≤ DOT_SEQ_MAX) := by
  induction fuel with
  | zero => intro ok i hf; omega
  | succ fuel ih =>
    intro ok i hf
    unfold dots_valid.loop1
    by_cases hc : ok = true ∧ i.toNat < vv.size
    · obtain ⟨hok, hlt⟩ := hc
      have hc1 : decide (i < vv.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff vv hs i).mpr hlt)
      simp only [hok, hc1, Bool.and_self, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨ok', i', heq, hiff⟩ := ih (decide (vv.getD i.toNat 0 ≤ DOT_SEQ_MAX)) (i + 1) (by omega)
      refine ⟨ok', i', heq, ?_⟩
      rw [hiff, hi1, decide_eq_true_eq]
      exact check_step vv.size i.toNat hlt (fun p => vv.getD p 0 ≤ DOT_SEQ_MAX)
    · obtain ⟨hc', hiff⟩ := check_exit vv hs ok i hc (fun p => vv.getD p 0 ≤ DOT_SEQ_MAX)
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨ok, i, rfl, hiff⟩

/-- What the second loop of `dots_valid` checks at cloud position `p`. -/
def CloudOk (vv cloud : Array UInt64) (p : Nat) : Prop :=
  (dotActor (cloud.getD p 0)).toNat < vv.size ∧
  (1 ≤ p → cloud.getD (p - 1) 0 < cloud.getD p 0) ∧
  dotSeq (cloud.getD p 0) > vv.getD (dotActor (cloud.getD p 0)).toNat 0 + 1

theorem dots_valid_loop2 (vv cloud : Array UInt64) (hv : vv.size < 2 ^ 32)
    (hs : cloud.size < 2 ^ 32) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), cloud.size - i.toNat < fuel →
    ∃ ok' i', dots_valid.loop2 vv cloud ok i fuel = some (ok', i') ∧
      (ok' = true ↔ ok = true ∧ ∀ p, i.toNat ≤ p → p < cloud.size → CloudOk vv cloud p) := by
  induction fuel with
  | zero => intro ok i hf; omega
  | succ fuel ih =>
    intro ok i hf
    unfold dots_valid.loop2
    by_cases hc : ok = true ∧ i.toNat < cloud.size
    · obtain ⟨hok, hlt⟩ := hc
      have hc1 : decide (i < cloud.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff cloud hs i).mpr hlt)
      simp only [hok, hc1, Bool.and_self, ↓reduceIte, dot_actor_eq, dot_seq_eq, Option.bind_eq_bind,
        Option.bind_some]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨ok', i', heq, hiff⟩ := ih _ (i + 1) (by omega)
      refine ⟨ok', i', heq, ?_⟩
      rw [hiff, hi1]
      have hstep : ((decide (dotActor (cloud.getD i.toNat 0) < vv.size.toUInt32) &&
            ((i == 0) || decide (cloud.getD (i - 1).toNat 0 < cloud.getD i.toNat 0))) &&
          decide (dotSeq (cloud.getD i.toNat 0) >
            vv.getD (dotActor (cloud.getD i.toNat 0)).toNat 0 + 1)) = true ↔
          CloudOk vv cloud i.toNat := by
        unfold CloudOk
        simp only [Bool.and_eq_true, first_or, decide_eq_true_eq, lt_size_iff vv hv]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun hp => by rw [← toNat_pred i hp]; exact h2 hp, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, fun hp => by rw [toNat_pred i hp]; exact h2 hp⟩, h3⟩
      rw [hstep]
      exact check_step cloud.size i.toNat hlt (CloudOk vv cloud)
    · obtain ⟨hc', hiff⟩ := check_exit cloud hs ok i hc (CloudOk vv cloud)
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨ok, i, rfl, hiff⟩

/-- What the third loop of `dots_valid` checks at entry position `p`. -/
def EntryOk (entries : Array Dotted) (vv cloud : Array UInt64) (p : Nat) : Prop :=
  dotSeq (entries.getD p default).dot ≠ 0 ∧
  (dotActor (entries.getD p default).dot).toNat < vv.size ∧
  ctxHas vv cloud.toList (entries.getD p default).dot ∧
  (1 ≤ p → dottedLess (entries.getD (p - 1) default) (entries.getD p default) = true)

theorem dots_valid_loop3 (entries : Array Dotted) (vv cloud : Array UInt64)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), (ok = true → cloud.toList.Pairwise (· < ·)) →
    cloud.size + (entries.size - i.toNat) < fuel →
    ∃ ok' i', dots_valid.loop3 entries vv cloud ok i fuel = some (ok', i') ∧
      (ok' = true ↔ ok = true ∧
        ∀ p, i.toNat ≤ p → p < entries.size → EntryOk entries vv cloud p) := by
  induction fuel with
  | zero => intro ok i _ hf; omega
  | succ fuel ih =>
    intro ok i hsorted hf
    unfold dots_valid.loop3
    by_cases hc : ok = true ∧ i.toNat < entries.size
    · obtain ⟨hok, hlt⟩ := hc
      have hc1 : decide (i < entries.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff entries he i).mpr hlt)
      have hctx := ctx_contains_spec vv cloud hv hcl (hsorted hok) (entries.getD i.toNat default).dot
        fuel (by omega)
      simp only [hok, hc1, Bool.and_self, ↓reduceIte, dot_actor_eq, dot_seq_eq, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, dotted_less_eq, hctx]
      have hi1 := toNat_succ i (by omega)
      have key : ∀ (ok2 : Bool), (ok2 = true ↔ EntryOk entries vv cloud i.toNat) →
          ∃ ok' i', dots_valid.loop3 entries vv cloud ok2 (i + 1) fuel = some (ok', i') ∧
            (ok' = true ↔ True ∧
              ∀ p, i.toNat ≤ p → p < entries.size → EntryOk entries vv cloud p) := by
        intro ok2 h2
        obtain ⟨ok', i', heq, hiff⟩ := ih ok2 (i + 1) (fun _ => hsorted hok) (by omega)
        refine ⟨ok', i', heq, ?_⟩
        rw [hiff, hi1, h2]
        exact check_step entries.size i.toNat hlt (EntryOk entries vv cloud)
      have hlast : ((i == 0) || dottedLess (entries.getD (i - 1).toNat default)
            (entries.getD i.toNat default)) = true ↔
          (1 ≤ i.toNat → dottedLess (entries.getD (i.toNat - 1) default)
            (entries.getD i.toNat default) = true) := by
        rw [first_or]
        constructor
        · intro h hp; rw [← toNat_pred i hp]; exact h hp
        · intro h hp; rw [toNat_pred i hp]; exact h hp
      by_cases hseq : dotSeq (entries.getD i.toNat default).dot = 0
      · have hb : (dotSeq (entries.getD i.toNat default).dot != 0) = false := by
          rw [hseq]; rfl
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Bool.false_and]
        exact key false ⟨fun h => absurd h (by decide), fun h => absurd hseq h.1⟩
      · have hb : (dotSeq (entries.getD i.toNat default).dot != 0) = true := bne_iff_ne.mpr hseq
        by_cases hact : (dotActor (entries.getD i.toNat default).dot).toNat < vv.size
        · have hb2 : decide (dotActor (entries.getD i.toNat default).dot < vv.size.toUInt32) = true :=
            decide_eq_true ((lt_size_iff vv hv _).mpr hact)
          simp only [hb, hb2, ↓reduceIte, Option.bind_some]
          refine key _ ?_
          unfold EntryOk
          rw [Bool.and_eq_true, decide_eq_true_eq, hlast]
          exact ⟨fun h => ⟨hseq, hact, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
        · have hb2 : decide (dotActor (entries.getD i.toNat default).dot < vv.size.toUInt32) = false :=
            decide_eq_false (fun h => hact ((lt_size_iff vv hv _).mp h))
          simp only [hb, hb2, ↓reduceIte, Option.bind_some, Bool.false_eq_true, Bool.false_and]
          exact key false ⟨fun h => absurd h (by decide), fun h => absurd h.2.1 hact⟩
    · obtain ⟨hc', hiff⟩ := check_exit entries he ok i hc (EntryOk entries vv cloud)
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨ok, i, rfl, hiff⟩

/-- **`dots_valid` decides `DotsChecked`**: `DotsValid` together with the
clause that every entry's dot is observed. -/
theorem dots_valid_spec (entries : Array Dotted) (vv cloud : Array UInt64)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32) (fuel : Nat)
    (hf : entries.size + vv.size + cloud.size < fuel) :
    ∃ ok, dots_valid entries vv cloud fuel = some ok ∧
      (ok = true ↔ DotsChecked (stateOf entries vv cloud)) := by
  obtain ⟨ok1, i1, e1, h1⟩ := dots_valid_loop1 vv hv fuel
    (decide (vv.size.toUInt32 ≤ DOT_ACTOR_LIMIT)) 0 (by simp; omega)
  obtain ⟨ok2, i2, e2, h2⟩ := dots_valid_loop2 vv cloud hv hcl fuel ok1 0 (by simp; omega)
  have hadj := pairwise_iff_adj (· < ·) (fun _ _ _ => UInt64.lt_trans) cloud 0
  have hsorted : ok2 = true → cloud.toList.Pairwise (· < ·) := by
    intro h
    rw [hadj]
    intro p hp hps
    exact ((h2.mp h).2 p (by simp) hps).2.1 hp
  obtain ⟨ok3, i3, e3, h3⟩ := dots_valid_loop3 entries vv cloud he hv hcl fuel ok2 0 hsorted
    (by simp; omega)
  refine ⟨ok3, ?_, ?_⟩
  · unfold dots_valid
    simp only [Option.bind_eq_bind, e1, Option.bind_some, e2, e3]
    rfl
  · have hlim : vv.size.toUInt32 ≤ DOT_ACTOR_LIMIT ↔ vv.size ≤ 65536 := by
      rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hv]; rfl
    have h0 : (0 : UInt32).toNat = 0 := rfl
    rw [h3, h2, h1, decide_eq_true_eq, hlim]
    simp only [h0, Nat.zero_le, true_implies]
    have hadjE := pairwise_iff_adj (fun x y : Dotted => dottedLess x y = true) dottedLess_trans
      entries default
    -- The cloud check in naturals, given the sequence bound.
    have hgap : (∀ p, p < vv.size → vv.getD p 0 ≤ DOT_SEQ_MAX) → ∀ (d : UInt64),
        (dotActor d).toNat < vv.size →
        (dotSeq d > vv.getD (dotActor d).toNat 0 + 1 ↔
          (vv.getD (dotActor d).toNat 0).toNat + 1 < (dotSeq d).toNat) := by
      intro hseqs d ha
      have hb := hseqs _ ha
      rw [UInt64.le_iff_toNat_le, seq_max_toNat] at hb
      show vv.getD (dotActor d).toNat 0 + 1 < dotSeq d ↔ _
      rw [UInt64.lt_iff_toNat_lt, toNat_succ64 _ (by omega)]
    constructor
    · rintro ⟨⟨⟨hact, hseqs⟩, hcloud⟩, hent⟩
      refine ⟨⟨?_, ?_, hact, hseqs, ?_⟩, ?_⟩
      · exact hadjE.mpr (fun p hp hps => (hent p hps).2.2.2 hp)
      · exact hadj.mpr (fun p hp hps => (hcloud p hps).2.1 hp)
      · intro d hd
        obtain ⟨p, hp, rfl⟩ := (mem_iff_getD cloud 0 d).mp hd
        exact ⟨(hcloud p hp).1, (hgap hseqs _ (hcloud p hp).1).mp (hcloud p hp).2.2⟩
      · intro e hmem
        obtain ⟨p, hp, rfl⟩ := (mem_iff_getD entries default e).mp hmem
        exact ⟨(hent p hp).1, (hent p hp).2.1, (hent p hp).2.2.1⟩
    · rintro ⟨hval, hobs⟩
      refine ⟨⟨⟨hval.actors, hval.seqs⟩, ?_⟩, ?_⟩
      · intro p hp
        have hmem : cloud.getD p 0 ∈ cloud.toList := (mem_iff_getD cloud 0 _).mpr ⟨p, hp, rfl⟩
        have hc := hval.compact _ hmem
        exact ⟨hc.1, fun hp1 => hadj.mp hval.cloud_sorted p hp1 hp,
          (hgap hval.seqs _ hc.1).mpr hc.2⟩
      · intro p hp
        have hmem : entries.getD p default ∈ entries.toList :=
          (mem_iff_getD entries default _).mpr ⟨p, hp, rfl⟩
        have ho := hobs _ hmem
        exact ⟨ho.1, ho.2.1, ho.2.2, fun hp1 => hadjE.mp hval.entries_sorted p hp1 hp⟩

theorem dots_valid_true (entries : Array Dotted) (vv cloud : Array UInt64)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32) (fuel : Nat)
    (hf : entries.size + vv.size + cloud.size < fuel)
    (h : dots_valid entries vv cloud fuel = some true) : DotsChecked (stateOf entries vv cloud) := by
  obtain ⟨ok, heq, hiff⟩ := dots_valid_spec entries vv cloud he hv hcl fuel hf
  rw [heq] at h
  exact hiff.mp (Option.some.inj h)

/-- **The join keeps every entry's dot observed.** -/
theorem dotsJoinState_observed (a b : DotsState) (oa : DotsObserved a) (ob : DotsObserved b)
    (hv : a.vv.size = b.vv.size) : DotsObserved (dotsJoinState a b) := by
  intro e he
  have hw : ∀ w, ctxHas a.vv a.cloud w ∨ ctxHas b.vv b.cloud w →
      ctxHas (dotsJoinState a b).vv (dotsJoinState a b).cloud w := by
    intro w h
    show ctxHas (compactL _ _).1 (compactL _ _).2 w
    rw [compactL_ctxHas, join_ctxHas _ _ _ _ hv]; exact h
  rw [dotsJoinState_vv_size]
  rcases dotsJoin_subset _ _ _ _ e he with h | h
  · exact ⟨(oa e h).1, (oa e h).2.1, hw _ (Or.inl (oa e h).2.2)⟩
  · exact ⟨(ob e h).1, by rw [hv]; exact (ob e h).2.1, hw _ (Or.inr (ob e h).2.2)⟩

theorem dotsJoinState_checked (a b : DotsState) (ca : DotsChecked a) (cb : DotsChecked b)
    (hv : a.vv.size = b.vv.size) : DotsChecked (dotsJoinState a b) :=
  ⟨dotsJoinState_valid a b ca.1 cb.1 hv, dotsJoinState_observed a b ca.2 cb.2 hv⟩

/-! ## Reads through stores, windows and prefixes -/

theorem getD_set {α : Type} (xs : Array α) (i k : Nat) (v d : α) :
    (xs.setIfInBounds i v).getD k d = if i = k ∧ i < xs.size then v else xs.getD k d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = k
  · subst h
    by_cases hi : i < xs.size
    · simp [hi]
    · simp [hi, Array.getD_eq_getD_getElem?]
  · simp [h, Array.getD_eq_getD_getElem?]

theorem getD_ge {α : Type} (xs : Array α) (p : Nat) (d : α) (h : xs.size ≤ p) : xs.getD p d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]

/-- A read of a window `items[lo, hi)`. -/
theorem getD_extract {α : Type} (items : Array α) (lo hi q : Nat) (d : α) (hhi : hi ≤ items.size)
    (hq : lo + q < hi) : (items.extract lo hi).getD q d = items.getD (lo + q) d := by
  rw [getD_getElem _ q d (by simp; omega), getD_getElem items _ d (by omega)]
  simp

/-- A read after a window `w` taken at `lo` is written back. -/
theorem getD_window {α : Type} (items w : Array α) (lo p : Nat) (d : α)
    (h : lo + w.size ≤ items.size) :
    ((items.extract 0 lo ++ w) ++ items.extract (lo + w.size) items.size).getD p d =
      if lo ≤ p ∧ p < lo + w.size then w.getD (p - lo) d else items.getD p d := by
  by_cases hp : p < items.size
  · rw [getD_getElem _ p d (by simp; omega)]
    by_cases h1 : p < lo
    · rw [if_neg (by omega), getD_getElem items p d hp]
      rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega)]
      simp
    · by_cases h2 : p < lo + w.size
      · rw [if_pos ⟨by omega, h2⟩, getD_getElem w _ d (by omega)]
        rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by simp; omega)]
        simp
        congr 1; omega
      · rw [if_neg (by omega), getD_getElem items p d hp]
        rw [Array.getElem_append_right (by simp; omega)]
        simp
        congr 1; omega
  · rw [getD_ge _ p d (by simp; omega), if_neg (by omega), getD_ge items p d (by omega)]

theorem window_size {α : Type} (items w : Array α) (lo : Nat) (h : lo + w.size ≤ items.size) :
    ((items.extract 0 lo ++ w) ++ items.extract (lo + w.size) items.size).size = items.size := by
  simp; omega

/-- Membership in the first `n` elements, by index. -/
theorem mem_take_iff {α : Type} (xs : Array α) (d : α) (n : Nat) (hn : n ≤ xs.size) (e : α) :
    e ∈ xs.toList.take n ↔ ∃ p, p < n ∧ xs.getD p d = e := by
  constructor
  · intro h
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem h
    have hp' : p < n := by simp at hp; omega
    exact ⟨p, hp', by rw [getD_getElem xs p d (by omega)]; simpa using hpe⟩
  · rintro ⟨p, hp, rfl⟩
    rw [getD_getElem xs p d (by omega)]
    apply List.mem_iff_getElem.mpr
    exact ⟨p, by simp; omega, by simp⟩

/-! ## Shifting a window up by one -/

/-- The loop of `words_shift_up`: positions `1..j` of the window receive
their left neighbors, from the top down; `j` is the loop index plus one. -/
theorem words_shift_up_loop (items : Array UInt64) (w_lo : Nat) (fuel : Nat) :
    ∀ (j : Nat) (w : Array UInt64) (k : UInt32), w.size < 2 ^ 32 →
    (k.toNat + 1) % 2 ^ 32 = j → j < w.size → j < fuel →
    ∃ w' k', words_shift_up.loop1 items w w_lo k fuel = some (items, w', k') ∧
      w'.size = w.size ∧
      ∀ p, w'.getD p 0 = if 1 ≤ p ∧ p ≤ j then w.getD (p - 1) 0 else w.getD p 0 := by
  induction fuel with
  | zero => intro j w k _ _ _ hf; omega
  | succ fuel ih =>
    intro j w k hw hk hj hf
    unfold words_shift_up.loop1
    have hklt := k.toNat_lt
    have hm : (w.size.toUInt32 - 1).toNat = w.size - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, size_toUInt32 w hw]; show 1 ≤ w.size; omega), size_toUInt32 w hw]
      rfl
    by_cases hj0 : j = 0
    · have hc : decide (k < w.size.toUInt32 - 1) = false := by
        apply decide_eq_false; rw [UInt32.lt_iff_toNat_lt, hm]; omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨w, k, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]
    · have hkj : k.toNat + 1 = j := by omega
      have hc : decide (k < w.size.toUInt32 - 1) = true := by
        apply decide_eq_true; rw [UInt32.lt_iff_toNat_lt, hm]; omega
      simp only [hc, ↓reduceIte]
      have hk1 := toNat_succ k (by omega)
      have hk2 : ((k - 1).toNat + 1) % 2 ^ 32 = j - 1 := by
        rw [UInt32.toNat_sub, show (1 : UInt32).toNat = 1 from rfl]; omega
      obtain ⟨w', k', heq, hsz, hread⟩ := ih (j - 1)
        (w.setIfInBounds (k + 1).toNat (w.getD k.toNat 0)) (k - 1)
        (by rw [Array.size_setIfInBounds]; exact hw) hk2
        (by rw [Array.size_setIfInBounds]; omega) (by omega)
      refine ⟨w', k', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hk1, getD_set, getD_set]
      by_cases hp : 1 ≤ p ∧ p ≤ j - 1
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpj : p = j
        · rw [if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
          congr 1; omega
        · rw [if_neg (by omega), if_neg (by omega)]

/-- **`words_shift_up` moves `items[at, count)` up by one.** -/
theorem words_shift_up_spec (items : Array UInt64) (at_ count : UInt32) (hs : items.size < 2 ^ 32)
    (hat : at_.toNat ≤ count.toNat) (hcount : count.toNat < items.size) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ out, words_shift_up items at_ count fuel = some ((), out) ∧ out.size = items.size ∧
      ∀ p, out.getD p 0 =
        if at_.toNat < p ∧ p ≤ count.toNat then items.getD (p - 1) 0 else items.getD p 0 := by
  unfold words_shift_up
  by_cases hlt : at_.toNat < count.toNat
  · have hc1 : decide (at_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
    have hc2 : decide (count < items.size.toUInt32) = true :=
      decide_eq_true ((lt_size_iff items hs count).mpr hcount)
    have hcount1 := toNat_succ count (by omega)
    have hwsz : (items.extract at_.toNat (count + 1).toNat).size = count.toNat + 1 - at_.toNat := by
      rw [hcount1]; simp; omega
    have hw32 := size_toUInt32 (items.extract at_.toNat (count + 1).toNat) (by rw [hwsz]; omega)
    have hc3 : decide ((items.extract at_.toNat (count + 1).toNat).size.toUInt32 ≥ 2) = true := by
      apply decide_eq_true
      show (2 : UInt32) ≤ _
      rw [UInt32.le_iff_toNat_le, hw32, hwsz]; show 2 ≤ _; omega
    have hk : ((items.extract at_.toNat (count + 1).toNat).size.toUInt32 - 2).toNat =
        count.toNat - 1 - at_.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, hw32, hwsz]; show 2 ≤ _; omega), hw32, hwsz]
      show _ - 2 = _; omega
    obtain ⟨w', k', heq, hsz, hread⟩ := words_shift_up_loop items at_.toNat fuel
      (count.toNat - at_.toNat) (items.extract at_.toNat (count + 1).toNat) _
      (by rw [hwsz]; omega) (by rw [hk]; omega) (by rw [hwsz]; omega) (by omega)
    simp only [hc1, hc2, hc3, Bool.and_self, ↓reduceIte, Option.bind_eq_bind, heq, Option.bind_some,
      Option.pure_def]
    have hw' : at_.toNat + w'.size ≤ items.size := by rw [hsz, hwsz]; omega
    refine ⟨_, rfl, ?_, fun p => ?_⟩
    · rw [window_size _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), window_size _ _ _ hw']
    · rw [getD_window _ _ _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), getD_window _ _ _ _ _ hw']
      rw [hsz, hwsz]
      by_cases hp : at_.toNat ≤ p ∧ p < at_.toNat + (count.toNat + 1 - at_.toNat)
      · rw [if_pos hp, hread]
        by_cases hp2 : 1 ≤ p - at_.toNat ∧ p - at_.toNat ≤ count.toNat - at_.toNat
        · rw [if_pos hp2, if_pos (by omega), getD_extract _ _ _ _ _ (by omega) (by omega)]
          congr 1; omega
        · rw [if_neg hp2, if_neg (by omega), getD_extract _ _ _ _ _ (by omega) (by omega)]
          congr 1; omega
      · rw [if_neg hp, if_neg hp, if_neg (by omega)]
  · have hc1 : decide (at_ < count) = false :=
      decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
    simp only [hc1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]
    refine ⟨items, rfl, rfl, fun p => ?_⟩
    rw [if_neg (by omega)]

/-! ## G-Set: add -/

theorem take_pairwise_getD {α : Type} (r : α → α → Prop) (xs : Array α) (d : α) (n : Nat)
    (hn : n ≤ xs.size) (h : (xs.toList.take n).Pairwise r) (p q : Nat) (hpq : p < q) (hq : q < n) :
    r (xs.getD p d) (xs.getD q d) := by
  have := List.pairwise_iff_getElem.mp h p q (by simp; omega) (by simp; omega) hpq
  rw [getD_getElem xs p d (by omega), getD_getElem xs q d (by omega)]
  simpa using this

/-- The binary search of `gset_lower_span` over a sorted prefix of length
`n`. -/
theorem gset_lower_span_loop (items : Array UInt64) (n : Nat) (hn : n ≤ items.size)
    (hsz : items.size < 2 ^ 32)
    (hs : ∀ p q, p < q → q < n → items.getD p 0 < items.getD q 0) (key : UInt64) (fuel : Nat) :
    ∀ (lo hi : UInt32), lo.toNat ≤ hi.toNat → hi.toNat ≤ n →
    (∀ p, p < lo.toNat → items.getD p 0 < key) →
    (∀ p, hi.toNat ≤ p → p < n → key ≤ items.getD p 0) →
    hi.toNat - lo.toNat < fuel →
    ∃ lo' hi', gset_lower_span.loop1 items key lo hi fuel = some (lo', hi') ∧ lo'.toNat ≤ n ∧
      (∀ p, p < lo'.toNat → items.getD p 0 < key) ∧
      (∀ p, lo'.toNat ≤ p → p < n → key ≤ items.getD p 0) := by
  induction fuel with
  | zero => intro lo hi _ _ _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hle hhi hbelow habove hf
    unfold gset_lower_span.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hc : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte]
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub, show (2 : UInt32).toNat = 2 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hm1 : lo.toNat ≤ (lo + (hi - lo) / 2).toNat := by omega
      have hm2 : (lo + (hi - lo) / 2).toNat < hi.toNat := by omega
      by_cases hk : items.getD (lo + (hi - lo) / 2).toNat 0 < key
      · have hc2 : decide (items.getD (lo + (hi - lo) / 2).toNat 0 < key) = true := decide_eq_true hk
        simp only [hc2, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        have hs1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
        refine ih _ _ (by omega) hhi ?_ habove (by omega)
        intro p hp
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact UInt64.lt_trans (hs p _ (by omega) (by omega)) hk
      · have hc2 : decide (items.getD (lo + (hi - lo) / 2).toNat 0 < key) = false := decide_eq_false hk
        simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        refine ih _ _ hm1 (by omega) hbelow ?_ (by omega)
        intro p hp hps
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact UInt64.not_lt.mp hk
        · exact UInt64.le_trans (UInt64.not_lt.mp hk) (UInt64.le_of_lt (hs _ p (by omega) hps))
    · have hc : decide (lo < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lo, hi, rfl, by omega, hbelow, ?_⟩
      intro p hp hps
      exact habove p (by omega) hps

theorem gset_lower_span_spec (items : Array UInt64) (count : UInt32)
    (hcount : count.toNat ≤ items.size) (hsz : items.size < 2 ^ 32)
    (hv : GSetValid (items.toList.take count.toNat)) (key : UInt64) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ at_, gset_lower_span items count key fuel = some (at_, items) ∧ at_.toNat ≤ count.toNat ∧
      (∀ p, p < at_.toNat → items.getD p 0 < key) ∧
      (∀ p, at_.toNat ≤ p → p < count.toNat → key ≤ items.getD p 0) := by
  obtain ⟨lo', hi', heq, h1, h2, h3⟩ := gset_lower_span_loop items count.toNat hcount hsz
    (take_pairwise_getD (· < ·) items 0 count.toNat hcount hv) key fuel 0 count (by simp)
    (Nat.le_refl _) (by simp) (by intro p hp hps; omega) (by simpa using hf)
  refine ⟨lo', ?_, h1, h2, h3⟩
  unfold gset_lower_span
  simp only [Option.bind_eq_bind, heq, Option.bind_some]
  rfl

/-- `gset_add` refuses a count beyond the storage. -/
theorem gset_add_shape (items : Array UInt64) (count : UInt32) (key : UInt64) (fuel : Nat)
    (hs : items.size < 2 ^ 32) (h : items.size < count.toNat) :
    gset_add items count key fuel = some (.Err .ShapeMismatch, items) := by
  have hc : decide (count > items.size.toUInt32) = true := by
    apply decide_eq_true
    show items.size.toUInt32 < count
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hs]; exact h
  unfold gset_add
  simp only [hc, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- **`gset_add` refines the model.** On a valid set of `count` words in
storage of representable length, with fuel above the count: a word already
present leaves everything as it is; a new word with no room is refused with
`Err(.Full)` and nothing written; otherwise the result is `Ok(count + 1)`,
the live prefix is the sorted insertion — which is the merge function
`gsetUnion` applied to the old set and the singleton delta — and the words
past it are untouched. -/
theorem gset_add_spec (items : Array UInt64) (count : UInt32) (key : UInt64)
    (hs : items.size < 2 ^ 32) (hcount : count.toNat ≤ items.size)
    (hv : GSetValid (items.toList.take count.toNat)) (fuel : Nat) (hf : count.toNat < fuel) :
    (key ∈ items.toList.take count.toNat → gset_add items count key fuel = some (.Ok count, items)) ∧
    (¬ key ∈ items.toList.take count.toNat → count.toNat = items.size →
      gset_add items count key fuel = some (.Err .Full, items)) ∧
    (¬ key ∈ items.toList.take count.toNat → count.toNat < items.size →
      ∃ out, gset_add items count key fuel = some (.Ok (count + 1), out) ∧
        out.size = items.size ∧ (count + 1).toNat = count.toNat + 1 ∧
        out.toList.take (count.toNat + 1) = gsetUnion (items.toList.take count.toNat) [key] ∧
        ∀ p, count.toNat < p → out.getD p 0 = items.getD p 0) := by
  obtain ⟨at_, hlow, hat, hbelow, habove⟩ :=
    gset_lower_span_spec items count hcount hs hv key fuel hf
  have hc0 : decide (count > items.size.toUInt32) = false := by
    apply decide_eq_false
    show ¬ items.size.toUInt32 < count
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hs]; omega
  have hsorted := take_pairwise_getD (· < ·) items 0 count.toNat hcount hv
  have hfound : key ∈ items.toList.take count.toNat ↔
      at_.toNat < count.toNat ∧ items.getD at_.toNat 0 = key := by
    rw [mem_take_iff items 0 count.toNat hcount]
    constructor
    · rintro ⟨p, hp, hpe⟩
      have h1 : ¬ p < at_.toNat := fun h => by
        have := hbelow p h; rw [hpe] at this; exact UInt64.lt_irrefl _ this
      by_cases h2 : p = at_.toNat
      · exact ⟨by omega, h2 ▸ hpe⟩
      · have h3 := hsorted at_.toNat p (by omega) hp
        rw [hpe] at h3
        exact absurd (UInt64.lt_of_lt_of_le h3 (habove at_.toNat (Nat.le_refl _) (by omega)))
          (UInt64.lt_irrefl _)
    · rintro ⟨h1, h2⟩; exact ⟨at_.toNat, h1, h2⟩
  have hcond : ((decide (at_ < count)) && (items.getD at_.toNat 0 == key)) =
      decide (key ∈ items.toList.take count.toNat) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_true_eq, hfound,
      UInt32.lt_iff_toNat_lt]
  unfold gset_add
  simp only [hc0, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, hlow, Option.bind_some, hcond,
    Option.pure_def]
  refine ⟨fun hin => ?_, fun hnot hfull => ?_, fun hnot hroom => ?_⟩
  · simp only [decide_eq_true hin, ↓reduceIte, Option.bind_some]
  · have hc2 : (count == items.size.toUInt32) = true := by
      rw [beq_iff_eq]; apply UInt32.toNat.inj; rw [size_toUInt32 items hs]; exact hfull
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hc2, Option.bind_some]
  · have hc2 : (count == items.size.toUInt32) = false := by
      apply beq_false_of_ne
      intro h
      have := congrArg UInt32.toNat h
      rw [size_toUInt32 items hs] at this; omega
    obtain ⟨o1, hshift, hsz1, hread1⟩ := words_shift_up_spec items at_ count hs hat hroom fuel hf
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hc2, hshift, Option.bind_some]
    have hc1 := toNat_succ count (by omega)
    have hout : ∀ p, (o1.setIfInBounds at_.toNat key).getD p 0 =
        if p = at_.toNat then key
        else if at_.toNat < p ∧ p ≤ count.toNat then items.getD (p - 1) 0 else items.getD p 0 := by
      intro p
      rw [getD_set, hread1]
      by_cases hp : p = at_.toNat
      · rw [if_pos ⟨hp.symm, by omega⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1.symm), if_neg hp]
    have hosz : (o1.setIfInBounds at_.toNat key).size = items.size := by
      rw [Array.size_setIfInBounds, hsz1]
    have hnf : ¬ (at_.toNat < count.toNat ∧ items.getD at_.toNat 0 = key) := fun h => hnot (hfound.mpr h)
    refine ⟨_, rfl, hosz, hc1, ?_, fun p hp => ?_⟩
    · have hvalid : GSetValid ((o1.setIfInBounds at_.toNat key).toList.take (count.toNat + 1)) := by
        unfold GSetValid
        rw [take_pairwise_iff (· < ·) (fun _ _ _ => UInt64.lt_trans) _ 0 _ (by omega)]
        intro p hp1 hpn
        rw [hout, hout]
        by_cases h1 : p < at_.toNat
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hsorted (p - 1) p (by omega) (by omega)
        · by_cases h2 : p = at_.toNat
          · rw [if_neg (by omega), if_neg (by omega), if_pos h2]
            exact hbelow (p - 1) (by omega)
          · by_cases h3 : p = at_.toNat + 1
            · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
              have hle := habove at_.toNat (Nat.le_refl _) (by omega)
              rw [show p - 1 = at_.toNat by omega]
              rw [UInt64.lt_iff_toNat_lt]
              rw [UInt64.le_iff_toNat_le] at hle
              have hne : (items.getD at_.toNat 0).toNat ≠ key.toNat :=
                fun h => hnf ⟨by omega, UInt64.toNat.inj h⟩
              omega
            · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
              exact hsorted (p - 1 - 1) (p - 1) (by omega) (by omega)
      apply gsetOf_inj _ _ hvalid (gsetUnion_valid _ _ hv (List.pairwise_singleton _ _))
      funext x
      apply propext
      show x ∈ _ ↔ x ∈ gsetUnion _ _
      rw [gsetUnion_mem, mem_take_iff _ 0 _ (by omega), mem_take_iff items 0 _ hcount,
        List.mem_singleton]
      constructor
      · rintro ⟨p, hp, hpe⟩
        rw [hout] at hpe
        by_cases h1 : p = at_.toNat
        · rw [if_pos h1] at hpe; exact Or.inr hpe.symm
        · rw [if_neg h1] at hpe
          by_cases h2 : at_.toNat < p ∧ p ≤ count.toNat
          · rw [if_pos h2] at hpe; exact Or.inl ⟨p - 1, by omega, hpe⟩
          · rw [if_neg h2] at hpe; exact Or.inl ⟨p, by omega, hpe⟩
      · rintro (⟨q, hq, hqe⟩ | hx)
        · by_cases h1 : q < at_.toNat
          · exact ⟨q, by omega, by rw [hout, if_neg (by omega), if_neg (by omega)]; exact hqe⟩
          · refine ⟨q + 1, by omega, ?_⟩
            rw [hout, if_neg (by omega), if_pos (by omega)]; exact hqe
        · exact ⟨at_.toNat, by omega, by rw [hout, if_pos rfl]; exact hx.symm⟩
    · rw [hout, if_neg (by omega), if_neg (by omega)]

/-- **Add is the join with the singleton delta**, in the model: the set the
extracted `gset_add` leaves denotes `(setLattice UInt64).join` of the old set
and `single key`. -/
theorem gset_add_refines (pre : List UInt64) (key : UInt64) :
    gsetOf (gsetUnion pre [key]) = (setLattice UInt64).join (gsetOf pre) (single key) := by
  rw [gsetUnion_refines]
  congr 1
  funext x
  exact propext List.mem_singleton

/-! ## LWW-Element-Set: add and remove -/

/-- The binary search of `lwwset_lower_span` over a sorted prefix of length
`n`. -/
theorem lwwset_lower_span_loop (items : Array LwwElem) (n : Nat) (hn : n ≤ items.size)
    (hsz : items.size < 2 ^ 32)
    (hs : ∀ p q, p < q → q < n → (items.getD p default).key < (items.getD q default).key) (key : UInt64) (fuel : Nat) :
    ∀ (lo hi : UInt32), lo.toNat ≤ hi.toNat → hi.toNat ≤ n →
    (∀ p, p < lo.toNat → (items.getD p default).key < key) →
    (∀ p, hi.toNat ≤ p → p < n → key ≤ (items.getD p default).key) →
    hi.toNat - lo.toNat < fuel →
    ∃ lo' hi', lwwset_lower_span.loop1 items key lo hi fuel = some (lo', hi') ∧ lo'.toNat ≤ n ∧
      (∀ p, p < lo'.toNat → (items.getD p default).key < key) ∧
      (∀ p, lo'.toNat ≤ p → p < n → key ≤ (items.getD p default).key) := by
  induction fuel with
  | zero => intro lo hi _ _ _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hle hhi hbelow habove hf
    unfold lwwset_lower_span.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hc : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte]
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub, show (2 : UInt32).toNat = 2 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hm1 : lo.toNat ≤ (lo + (hi - lo) / 2).toNat := by omega
      have hm2 : (lo + (hi - lo) / 2).toNat < hi.toNat := by omega
      by_cases hk : (items.getD (lo + (hi - lo) / 2).toNat default).key < key
      · have hc2 : decide ((items.getD (lo + (hi - lo) / 2).toNat default).key < key) = true := decide_eq_true hk
        simp only [hc2, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        have hs1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
        refine ih _ _ (by omega) hhi ?_ habove (by omega)
        intro p hp
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact UInt64.lt_trans (hs p _ (by omega) (by omega)) hk
      · have hc2 : decide ((items.getD (lo + (hi - lo) / 2).toNat default).key < key) = false := decide_eq_false hk
        simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        refine ih _ _ hm1 (by omega) hbelow ?_ (by omega)
        intro p hp hps
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact UInt64.not_lt.mp hk
        · exact UInt64.le_trans (UInt64.not_lt.mp hk) (UInt64.le_of_lt (hs _ p (by omega) hps))
    · have hc : decide (lo < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lo, hi, rfl, by omega, hbelow, ?_⟩
      intro p hp hps
      exact habove p (by omega) hps

theorem lwwset_lower_span_spec (items : Array LwwElem) (count : UInt32)
    (hcount : count.toNat ≤ items.size) (hsz : items.size < 2 ^ 32)
    (hv : (items.toList.take count.toNat).Pairwise (fun x y => x.key < y.key)) (key : UInt64) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ at_, lwwset_lower_span items count key fuel = some (at_, items) ∧ at_.toNat ≤ count.toNat ∧
      (∀ p, p < at_.toNat → (items.getD p default).key < key) ∧
      (∀ p, at_.toNat ≤ p → p < count.toNat → key ≤ (items.getD p default).key) := by
  obtain ⟨lo', hi', heq, h1, h2, h3⟩ := lwwset_lower_span_loop items count.toNat hcount hsz
    (take_pairwise_getD (fun x y : LwwElem => x.key < y.key) items default count.toNat hcount hv) key fuel 0 count (by simp)
    (Nat.le_refl _) (by simp) (by intro p hp hps; omega) (by simpa using hf)
  refine ⟨lo', ?_, h1, h2, h3⟩
  unfold lwwset_lower_span
  simp only [Option.bind_eq_bind, heq, Option.bind_some]
  rfl


/-- The delta of an add or a remove at timestamp `ts`: one record. -/
abbrev lwwDelta (key ts : UInt64) (remove : Bool) : LwwElem :=
  { key := key, add := if remove then 0 else ts, rm := if remove then ts else 0 }

theorem maxJoin_zero (a : UInt64) : maxJoin a 0 = a := by
  apply UInt64.toNat.inj
  rw [maxJoin_toNat]
  have : (0 : UInt64).toNat = 0 := rfl
  omega

/-- A valid layout whose records are those of `pre` under other keys plus
one record `new` under the delta's key, holding the later timestamps, is
the merge function applied to `pre` and the delta. -/
theorem lww_touch_eq (pre out : List LwwElem) (δ new : LwwElem) (vpre : LwwValid pre)
    (vout : LwwValid out) (hδ : δ.add ≠ 0 ∨ δ.rm ≠ 0)
    (hmem : ∀ e, e ∈ out ↔ e = new ∨ (e ∈ pre ∧ e.key ≠ δ.key)) (hkey : new.key = δ.key)
    (hnew : (new.add.toNat, new.rm.toNat) =
      (max (lwwOf pre δ.key).1 δ.add.toNat, max (lwwOf pre δ.key).2 δ.rm.toNat)) :
    out = lwwUnion pre [δ] := by
  have vδ : LwwValid [δ] := ⟨List.pairwise_singleton _ _, fun e he => by
    rw [List.mem_singleton.mp he]; exact hδ⟩
  apply lwwOf_inj _ _ vout (lwwUnion_valid _ _ vpre vδ)
  rw [lwwUnion_refines _ _ vpre.sorted vδ.sorted]
  funext k
  rw [lwwSet_join_apply]
  by_cases hk : δ.key = k
  · subst hk
    have hin : new ∈ out := (hmem new).mpr (Or.inl rfl)
    have := lwwOf_mem out vout.sorted new hin
    rw [hkey] at this
    rw [this, hnew]
    simp [lwwOf]
  · have hz : lwwOf [δ] k = (0, 0) := by simp [lwwOf, hk]
    rw [hz]
    by_cases hex : ∃ e, e ∈ pre ∧ e.key = k
    · obtain ⟨e, he, hek⟩ := hex
      have hin : e ∈ out := (hmem e).mpr (Or.inr ⟨he, by rw [hek]; exact fun h => hk h.symm⟩)
      rw [← hek, lwwOf_mem out vout.sorted e hin, lwwOf_mem pre vpre.sorted e he]
      simp
    · have h1 : lwwOf pre k = (0, 0) := lwwOf_absent pre k (fun e he hek => hex ⟨e, he, hek⟩)
      have h2 : lwwOf out k = (0, 0) := by
        apply lwwOf_absent
        intro e he hek
        rcases (hmem e).mp he with h | h
        · rw [h, hkey] at hek; exact hk hek
        · exact hex ⟨e, h.1, hek⟩
      rw [h1, h2]
      simp

/-- The loop of `lwwset_touch` moves `items[at, i)` up by one. -/
theorem lwwset_touch_loop (at_ : UInt32) (fuel : Nat) : ∀ (items : Array LwwElem) (i : UInt32),
    at_.toNat ≤ i.toNat → i.toNat < items.size → i.toNat - at_.toNat < fuel →
    ∃ out i', lwwset_touch.loop1 items at_ i fuel = some (out, i') ∧ out.size = items.size ∧
      ∀ p, out.getD p default =
        if at_.toNat < p ∧ p ≤ i.toNat then items.getD (p - 1) default else items.getD p default := by
  induction fuel with
  | zero => intro items i _ _ hf; omega
  | succ fuel ih =>
    intro items i hat hi hf
    unfold lwwset_touch.loop1
    by_cases hlt : at_.toNat < i.toNat
    · have hc : decide (i > at_) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte]
      have hi1 := toNat_pred i (by omega)
      obtain ⟨out, i', heq, hsz, hread⟩ := ih
        (items.setIfInBounds i.toNat (items.getD (i - 1).toNat default)) (i - 1) (by omega)
        (by rw [Array.size_setIfInBounds]; omega) (by omega)
      refine ⟨out, i', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, getD_set, getD_set]
      by_cases hp : at_.toNat < p ∧ p ≤ i.toNat - 1
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpi : p = i.toNat
        · rw [if_pos ⟨hpi.symm, hi⟩, if_pos (by omega), hpi]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hc : decide (i > at_) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨items, i, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

theorem lwwset_touch_shape (items : Array LwwElem) (count : UInt32) (key ts : UInt64)
    (remove : Bool) (fuel : Nat) (hs : items.size < 2 ^ 32) (h : items.size < count.toNat) :
    lwwset_touch items count key ts remove fuel = some (.Err .ShapeMismatch, items) := by
  have hc : decide (count > items.size.toUInt32) = true := by
    apply decide_eq_true
    show items.size.toUInt32 < count
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hs]; exact h
  unfold lwwset_touch
  simp only [hc, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- A zero timestamp ("never") is refused and nothing is written. -/
theorem lwwset_touch_invalid (items : Array LwwElem) (count : UInt32) (key : UInt64)
    (remove : Bool) (fuel : Nat) (hs : items.size < 2 ^ 32) (h : count.toNat ≤ items.size) :
    lwwset_touch items count key 0 remove fuel = some (.Err .Invalid, items) := by
  have hc : decide (count > items.size.toUInt32) = false := by
    apply decide_eq_false
    show ¬ items.size.toUInt32 < count
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hs]; omega
  unfold lwwset_touch
  simp only [hc, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]

/-- **`lwwset_touch` (add and remove) refines the model.** On a valid set
of `count` records, with a non-zero timestamp and fuel above the count: a
key already held gets the later timestamp in place; a new key with no room
is refused with `Err(.Full)` and nothing written; otherwise its record is
inserted in order and the result is `Ok(count + 1)`. In both successful
cases the live prefix is the merge function `lwwUnion` applied to the old
set and the one-record delta, and the records past it are untouched. -/
theorem lwwset_touch_spec (items : Array LwwElem) (count : UInt32) (key ts : UInt64)
    (remove : Bool) (hs : items.size < 2 ^ 32) (hcount : count.toNat ≤ items.size)
    (hv : LwwValid (items.toList.take count.toNat)) (hts : ts ≠ 0) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ((∃ e, e ∈ items.toList.take count.toNat ∧ e.key = key) →
      ∃ out, lwwset_touch items count key ts remove fuel = some (.Ok count, out) ∧
        out.size = items.size ∧
        out.toList.take count.toNat =
          lwwUnion (items.toList.take count.toNat) [lwwDelta key ts remove] ∧
        ∀ p, count.toNat ≤ p → out.getD p default = items.getD p default) ∧
    ((¬ ∃ e, e ∈ items.toList.take count.toNat ∧ e.key = key) → count.toNat = items.size →
      lwwset_touch items count key ts remove fuel = some (.Err .Full, items)) ∧
    ((¬ ∃ e, e ∈ items.toList.take count.toNat ∧ e.key = key) → count.toNat < items.size →
      ∃ out, lwwset_touch items count key ts remove fuel = some (.Ok (count + 1), out) ∧
        out.size = items.size ∧ (count + 1).toNat = count.toNat + 1 ∧
        out.toList.take (count.toNat + 1) =
          lwwUnion (items.toList.take count.toNat) [lwwDelta key ts remove] ∧
        ∀ p, count.toNat < p → out.getD p default = items.getD p default) := by
  obtain ⟨at_, hlow, hat, hbelow, habove⟩ :=
    lwwset_lower_span_spec items count hcount hs hv.sorted key fuel hf
  have hc0 : decide (count > items.size.toUInt32) = false := by
    apply decide_eq_false
    show ¬ items.size.toUInt32 < count
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hs]; omega
  have hts' : (ts == 0) = false := beq_false_of_ne hts
  have hsorted := take_pairwise_getD (fun x y : LwwElem => x.key < y.key) items default count.toNat
    hcount hv.sorted
  have hadj := (take_pairwise_iff (fun x y : LwwElem => x.key < y.key) (fun _ _ _ => UInt64.lt_trans)
    items default count.toNat hcount).mp hv.sorted
  have hmemp := mem_take_iff items default count.toNat hcount
  have hfound : (∃ e, e ∈ items.toList.take count.toNat ∧ e.key = key) ↔
      at_.toNat < count.toNat ∧ (items.getD at_.toNat default).key = key := by
    constructor
    · rintro ⟨e, he, hek⟩
      obtain ⟨p, hp, hpe⟩ := (hmemp e).mp he
      have hpk : (items.getD p default).key = key := by rw [hpe]; exact hek
      have h1 : ¬ p < at_.toNat := fun h => by
        have := hbelow p h; rw [hpk] at this; exact UInt64.lt_irrefl _ this
      by_cases h2 : p = at_.toNat
      · exact ⟨by omega, h2 ▸ hpk⟩
      · have h3 := hsorted at_.toNat p (by omega) hp
        rw [hpk] at h3
        exact absurd (UInt64.lt_of_lt_of_le h3 (habove at_.toNat (Nat.le_refl _) (by omega)))
          (UInt64.lt_irrefl _)
    · rintro ⟨h1, h2⟩; exact ⟨_, (hmemp _).mpr ⟨at_.toNat, h1, rfl⟩, h2⟩
  have hcond : ((decide (at_ < count)) && ((items.getD at_.toNat default).key == key)) =
      decide (∃ e, e ∈ items.toList.take count.toNat ∧ e.key = key) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_true_eq, hfound,
      UInt32.lt_iff_toNat_lt]
  have hδlive : (lwwDelta key ts remove).add ≠ 0 ∨ (lwwDelta key ts remove).rm ≠ 0 := by
    cases remove
    · exact Or.inl hts
    · exact Or.inr hts
  have hδkey : (lwwDelta key ts remove).key = key := rfl
  -- The key is held: its record is replaced by `new`.
  have present : (∃ e, e ∈ items.toList.take count.toNat ∧ e.key = key) → ∀ (new : LwwElem),
      new = lwwJoinElem (items.getD at_.toNat default) (lwwDelta key ts remove) →
      (items.setIfInBounds at_.toNat new).size = items.size ∧
      (items.setIfInBounds at_.toNat new).toList.take count.toNat =
        lwwUnion (items.toList.take count.toNat) [lwwDelta key ts remove] ∧
      ∀ p, count.toNat ≤ p → (items.setIfInBounds at_.toNat new).getD p default =
        items.getD p default := by
    intro hin new hnew
    obtain ⟨hatc, hatk⟩ := hfound.mp hin
    have hnk : new.key = key := by rw [hnew]; exact hatk
    have hout : ∀ p, (items.setIfInBounds at_.toNat new).getD p default =
        if p = at_.toNat then new else items.getD p default := by
      intro p
      rw [getD_set]
      by_cases hp : p = at_.toNat
      · rw [if_pos ⟨hp.symm, by omega⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1.symm), if_neg hp]
    have hkeys : ∀ p, ((items.setIfInBounds at_.toNat new).getD p default).key =
        (items.getD p default).key := by
      intro p
      rw [hout]
      by_cases hp : p = at_.toNat
      · rw [if_pos hp, hnk, hp, hatk]
      · rw [if_neg hp]
    have hosz : (items.setIfInBounds at_.toNat new).size = items.size := Array.size_setIfInBounds ..
    have hmemo := mem_take_iff (items.setIfInBounds at_.toNat new) default count.toNat (by omega)
    have hxin : items.getD at_.toNat default ∈ items.toList.take count.toNat :=
      (hmemp _).mpr ⟨at_.toNat, hatc, rfl⟩
    refine ⟨hosz, ?_, fun p hp => by rw [hout, if_neg (by omega)]⟩
    apply lww_touch_eq _ _ _ new hv ?_ hδlive ?_ (by rw [hnk, hδkey]) ?_
    · refine ⟨?_, ?_⟩
      · rw [take_pairwise_iff (fun x y : LwwElem => x.key < y.key) (fun _ _ _ => UInt64.lt_trans)
          _ default _ (by omega)]
        intro p hp1 hpn
        rw [hkeys, hkeys]
        exact hadj p hp1 hpn
      · intro e he
        obtain ⟨p, hp, hpe⟩ := (hmemo e).mp he
        rw [hout] at hpe
        by_cases hpa : p = at_.toNat
        · rw [if_pos hpa] at hpe
          rw [← hpe, hnew]
          rcases hv.live _ hxin with h | h
          · exact Or.inl (maxJoin_ne_zero _ _ (Or.inl h))
          · exact Or.inr (maxJoin_ne_zero _ _ (Or.inl h))
        · rw [if_neg hpa] at hpe
          exact hv.live e ((hmemp e).mpr ⟨p, hp, hpe⟩)
    · intro e
      rw [hmemo, hδkey]
      constructor
      · rintro ⟨p, hp, hpe⟩
        rw [hout] at hpe
        by_cases hpa : p = at_.toNat
        · rw [if_pos hpa] at hpe; exact Or.inl hpe.symm
        · rw [if_neg hpa] at hpe
          refine Or.inr ⟨(hmemp e).mpr ⟨p, hp, hpe⟩, ?_⟩
          rw [← hpe, ← hatk]
          intro heq
          by_cases hlt : p < at_.toNat
          · have := hsorted p at_.toNat hlt hatc
            rw [heq] at this; exact UInt64.lt_irrefl _ this
          · have := hsorted at_.toNat p (by omega) hp
            rw [heq] at this; exact UInt64.lt_irrefl _ this
      · rintro (h | ⟨he, hne⟩)
        · exact ⟨at_.toNat, hatc, by rw [hout, if_pos rfl, h]⟩
        · obtain ⟨q, hq, hqe⟩ := (hmemp e).mp he
          have hqa : q ≠ at_.toNat := fun h => hne (by rw [← hqe, h]; exact hatk)
          exact ⟨q, hq, by rw [hout, if_neg hqa]; exact hqe⟩
    · have hl := lwwOf_mem _ hv.sorted _ hxin
      rw [hatk] at hl
      rw [hδkey, hl, hnew]
      simp [lwwJoinElem, maxJoin_toNat]
  unfold lwwset_touch
  simp only [hc0, Bool.false_eq_true, ↓reduceIte, hts', Option.bind_eq_bind, hlow, Option.bind_some,
    hcond, Option.pure_def]
  refine ⟨fun hin => ?_, fun hnot hfull => ?_, fun hnot hroom => ?_⟩
  · simp only [decide_eq_true hin, ↓reduceIte, max_merge_eq, Option.bind_some]
    have hp := present hin
    cases remove
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      obtain ⟨h1, h2, h3⟩ := hp ⟨(items.getD at_.toNat default).key,
        maxJoin (items.getD at_.toNat default).add ts,
        (items.getD at_.toNat default).rm⟩ (by simp [lwwJoinElem, maxJoin_zero])
      exact ⟨_, rfl, h1, h2, h3⟩
    · simp only [↓reduceIte, Option.bind_some]
      obtain ⟨h1, h2, h3⟩ := hp ⟨(items.getD at_.toNat default).key,
        (items.getD at_.toNat default).add,
        maxJoin (items.getD at_.toNat default).rm ts⟩ (by simp [lwwJoinElem, maxJoin_zero])
      exact ⟨_, rfl, h1, h2, h3⟩
  · have hc2 : (count == items.size.toUInt32) = true := by
      rw [beq_iff_eq]; apply UInt32.toNat.inj; rw [size_toUInt32 items hs]; exact hfull
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hc2, Option.bind_some]
  · have hc2 : (count == items.size.toUInt32) = false := by
      apply beq_false_of_ne
      intro h
      have := congrArg UInt32.toNat h
      rw [size_toUInt32 items hs] at this; omega
    obtain ⟨o1, i', hshift, hsz1, hread1⟩ := lwwset_touch_loop at_ fuel items count hat hroom
      (by omega)
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hc2, hshift, Option.bind_some]
    have hc1 := toNat_succ count (by omega)
    have hnf : ¬ (at_.toNat < count.toNat ∧ (items.getD at_.toNat default).key = key) :=
      fun h => hnot (hfound.mpr h)
    have hout : ∀ p, (o1.setIfInBounds at_.toNat (lwwDelta key ts remove)).getD p default =
        if p = at_.toNat then lwwDelta key ts remove
        else if at_.toNat < p ∧ p ≤ count.toNat then items.getD (p - 1) default
        else items.getD p default := by
      intro p
      rw [getD_set, hread1]
      by_cases hp : p = at_.toNat
      · rw [if_pos ⟨hp.symm, by omega⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1.symm), if_neg hp]
    have hosz : (o1.setIfInBounds at_.toNat (lwwDelta key ts remove)).size = items.size := by
      rw [Array.size_setIfInBounds, hsz1]
    have hmemo := mem_take_iff (o1.setIfInBounds at_.toNat (lwwDelta key ts remove)) default
      (count.toNat + 1) (by omega)
    refine ⟨_, rfl, hosz, hc1, ?_, fun p hp => by rw [hout, if_neg (by omega), if_neg (by omega)]⟩
    apply lww_touch_eq _ _ _ (lwwDelta key ts remove) hv ?_ hδlive ?_ rfl ?_
    · refine ⟨?_, ?_⟩
      · rw [take_pairwise_iff (fun x y : LwwElem => x.key < y.key) (fun _ _ _ => UInt64.lt_trans)
          _ default _ (Nat.le_trans (by omega : count.toNat + 1 ≤ items.size) (Nat.le_of_eq hosz.symm))]
        intro p hp1 hpn
        rw [hout, hout]
        by_cases h1 : p < at_.toNat
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hsorted (p - 1) p (by omega) (by omega)
        · by_cases h2 : p = at_.toNat
          · rw [if_neg (by omega), if_neg (by omega), if_pos h2]
            exact hbelow (p - 1) (by omega)
          · by_cases h3 : p = at_.toNat + 1
            · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
              have hle := habove at_.toNat (Nat.le_refl _) (by omega)
              rw [show p - 1 = at_.toNat by omega]
              show key < _
              rw [UInt64.lt_iff_toNat_lt]
              rw [UInt64.le_iff_toNat_le] at hle
              have hne : ((items.getD at_.toNat default).key).toNat ≠ key.toNat :=
                fun h => hnf ⟨by omega, UInt64.toNat.inj h⟩
              omega
            · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
              exact hsorted (p - 1 - 1) (p - 1) (by omega) (by omega)
      · intro e he
        obtain ⟨p, hp, hpe⟩ := (hmemo e).mp he
        rw [hout] at hpe
        by_cases hpa : p = at_.toNat
        · rw [if_pos hpa] at hpe; rw [← hpe]; exact hδlive
        · rw [if_neg hpa] at hpe
          by_cases h2 : at_.toNat < p ∧ p ≤ count.toNat
          · rw [if_pos h2] at hpe; exact hv.live e ((hmemp e).mpr ⟨p - 1, by omega, hpe⟩)
          · rw [if_neg h2] at hpe; exact hv.live e ((hmemp e).mpr ⟨p, by omega, hpe⟩)
    · intro e
      rw [hmemo, hδkey]
      have hnokey : ∀ e, e ∈ items.toList.take count.toNat → e.key ≠ key :=
        fun e he hek => hnot ⟨e, he, hek⟩
      constructor
      · rintro ⟨p, hp, hpe⟩
        rw [hout] at hpe
        by_cases hpa : p = at_.toNat
        · rw [if_pos hpa] at hpe; exact Or.inl hpe.symm
        · rw [if_neg hpa] at hpe
          by_cases h2 : at_.toNat < p ∧ p ≤ count.toNat
          · rw [if_pos h2] at hpe
            have hin := (hmemp e).mpr ⟨p - 1, by omega, hpe⟩
            exact Or.inr ⟨hin, hnokey e hin⟩
          · rw [if_neg h2] at hpe
            have hin := (hmemp e).mpr ⟨p, by omega, hpe⟩
            exact Or.inr ⟨hin, hnokey e hin⟩
      · rintro (h | ⟨he, _⟩)
        · exact ⟨at_.toNat, by omega, by rw [hout, if_pos rfl, h]⟩
        · obtain ⟨q, hq, hqe⟩ := (hmemp e).mp he
          by_cases h1 : q < at_.toNat
          · exact ⟨q, by omega, by rw [hout, if_neg (by omega), if_neg (by omega)]; exact hqe⟩
          · refine ⟨q + 1, by omega, ?_⟩
            rw [hout, if_neg (by omega), if_pos (by omega)]; exact hqe
    · rw [hδkey, lwwOf_absent _ key (fun e he hek => hnot ⟨e, he, hek⟩)]
      simp

theorem lwwset_add_eq (items : Array LwwElem) (count : UInt32) (key ts : UInt64) (fuel : Nat) :
    lwwset_add items count key ts fuel = lwwset_touch items count key ts false fuel := by
  unfold lwwset_add
  cases lwwset_touch items count key ts false fuel with
  | none => rfl
  | some p => rfl

theorem lwwset_remove_eq (items : Array LwwElem) (count : UInt32) (key ts : UInt64) (fuel : Nat) :
    lwwset_remove items count key ts fuel = lwwset_touch items count key ts true fuel := by
  unfold lwwset_remove
  cases lwwset_touch items count key ts true fuel with
  | none => rfl
  | some p => rfl

/-- The one-record deltas denote the model's deltas. -/
theorem lwwOf_add_delta (key ts : UInt64) :
    lwwOf [lwwDelta key ts false] = lwwAddDelta key ts.toNat := by
  funext k
  by_cases h : key = k
  · simp [lwwOf, lwwAddDelta, h]
  · have h' : ¬ k = key := fun e => h e.symm
    simp [lwwOf, lwwAddDelta, h, h']

theorem lwwOf_remove_delta (key ts : UInt64) :
    lwwOf [lwwDelta key ts true] = lwwRemoveDelta key ts.toNat := by
  funext k
  by_cases h : key = k
  · simp [lwwOf, lwwRemoveDelta, h]
  · have h' : ¬ k = key := fun e => h e.symm
    simp [lwwOf, lwwRemoveDelta, h, h']

/-- **Add and remove are joins with their deltas**, in the model: the set
`lwwset_add` leaves denotes the join of the old set with `lwwAddDelta`, and
the set `lwwset_remove` leaves the join with `lwwRemoveDelta`. -/
theorem lwwset_add_refines (pre : List LwwElem) (hs : pre.Pairwise (fun x y => x.key < y.key))
    (key ts : UInt64) :
    lwwOf (lwwUnion pre [lwwDelta key ts false]) =
      (lwwSetLattice UInt64).join (lwwOf pre) (lwwAddDelta key ts.toNat) := by
  rw [lwwUnion_refines _ _ hs (List.pairwise_singleton _ _), lwwOf_add_delta]

theorem lwwset_remove_refines (pre : List LwwElem) (hs : pre.Pairwise (fun x y => x.key < y.key))
    (key ts : UInt64) :
    lwwOf (lwwUnion pre [lwwDelta key ts true]) =
      (lwwSetLattice UInt64).join (lwwOf pre) (lwwRemoveDelta key ts.toNat) := by
  rw [lwwUnion_refines _ _ hs (List.pairwise_singleton _ _), lwwOf_remove_delta]

/-! ## The delta-mutator law over the extraction -/

/-- **`gset_add` is `gset_merge` with the singleton delta.** If the add
stored a new word, any successful extracted merge of the old set (the span
`a`) with the one-word delta leaves the same live words as the add. -/
theorem gset_add_eq_merge_delta (items out a dst o : Array UInt64) (count n : UInt32)
    (key : UInt64) (hs : items.size < 2 ^ 32) (hcount : count.toNat < items.size)
    (hv : GSetValid (items.toList.take count.toNat)) (hnew : ¬ key ∈ items.toList.take count.toNat)
    (fuel : Nat) (hf : count.toNat + 1 < fuel)
    (hadd : gset_add items count key fuel = some (.Ok (count + 1), out))
    (ha : a.toList = items.toList.take count.toNat) (hd : dst.size < 2 ^ 32)
    (hmerge : gset_merge dst a #[key] fuel = some (.Ok n, o)) :
    o.toList.take n.toNat = out.toList.take (count + 1).toNat := by
  obtain ⟨out', heq, _, hc1, htake, _⟩ :=
    (gset_add_spec items count key hs (by omega) hv fuel (by omega)).2.2 hnew hcount
  rw [heq] at hadd
  have hout : out' = out := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hadd; exact hadd.2
  have hasz : a.size = count.toNat := by
    have := congrArg List.length ha
    simp at this; omega
  rw [gset_merge_ok dst a #[key] o n hd (by omega) (by simp) fuel (by rw [hasz]; simp; omega) hmerge,
    ha, hc1, ← hout, htake]

/-- **`lwwset_add` and `lwwset_remove` are `lwwset_merge` with the
one-record delta**: when the mutator succeeded with count `m`, any
successful extracted merge of the old set (the span `a`) with the delta
leaves the same live records. -/
theorem lwwset_touch_eq_merge_delta (items out a dst o : Array LwwElem) (count m n : UInt32)
    (key ts : UInt64) (remove : Bool) (hs : items.size < 2 ^ 32) (hcount : count.toNat ≤ items.size)
    (hv : LwwValid (items.toList.take count.toNat)) (hts : ts ≠ 0)
    (fuel : Nat) (hf : count.toNat + 1 < fuel)
    (htouch : lwwset_touch items count key ts remove fuel = some (.Ok m, out))
    (ha : a.toList = items.toList.take count.toNat) (hd : dst.size < 2 ^ 32)
    (hmerge : lwwset_merge dst a #[lwwDelta key ts remove] fuel = some (.Ok n, o)) :
    o.toList.take n.toNat = out.toList.take m.toNat := by
  have hasz : a.size = count.toNat := by
    have := congrArg List.length ha
    simp at this; omega
  have hm := lwwset_merge_ok dst a #[lwwDelta key ts remove] o n hd (by omega) (by simp) fuel
    (by rw [hasz]; simp; omega) hmerge
  rw [hm, ha]
  obtain ⟨h1, h2, h3⟩ := lwwset_touch_spec items count key ts remove hs hcount hv hts fuel (by omega)
  by_cases hin : ∃ e, e ∈ items.toList.take count.toNat ∧ e.key = key
  · obtain ⟨out', heq, _, htake, _⟩ := h1 hin
    rw [heq] at htouch
    simp only [Option.some.injEq, Prod.mk.injEq, Result_u32_Error.Ok.injEq] at htouch
    rw [← htouch.1, ← htouch.2, htake]
  · by_cases hfull : count.toNat = items.size
    · rw [h2 hin hfull] at htouch
      simp at htouch
    · obtain ⟨out', heq, _, hc1, htake, _⟩ := h3 hin (by omega)
      rw [heq] at htouch
      simp only [Option.some.injEq, Prod.mk.injEq, Result_u32_Error.Ok.injEq] at htouch
      rw [← htouch.1, ← htouch.2, hc1, htake]

/-! ## The merges, with the code's own validity check as the hypothesis -/

/-- **`gset_merge` on sources `gset_valid` accepts.** -/
theorem gset_merge_checked (dst a b : Array UInt64) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (fuel : Nat) (hf : a.size + b.size < fuel)
    (va : gset_valid a fuel = some true) (vb : gset_valid b fuel = some true)
    (hcap : (gsetUnion a.toList b.toList).length ≤ dst.size) :
    ∃ n out, gset_merge dst a b fuel = some (.Ok n, out) ∧ out.size = dst.size ∧
      GSetValid (out.toList.take n.toNat) ∧
      gsetOf (out.toList.take n.toNat) = (setLattice UInt64).join (gsetOf a.toList) (gsetOf b.toList) ∧
      out.toList.drop n.toNat = dst.toList.drop n.toNat :=
  gset_merge_refines dst a b hd ha hb (gset_valid_true a ha fuel (by omega) va)
    (gset_valid_true b hb fuel (by omega) vb) hcap fuel hf

/-- **`lwwset_merge` on sources `lwwset_valid` accepts.** -/
theorem lwwset_merge_checked (dst a b : Array LwwElem) (hd : dst.size < 2 ^ 32)
    (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32) (fuel : Nat) (hf : a.size + b.size < fuel)
    (va : lwwset_valid a fuel = some true) (vb : lwwset_valid b fuel = some true)
    (hcap : (lwwUnion a.toList b.toList).length ≤ dst.size) :
    ∃ n out, lwwset_merge dst a b fuel = some (.Ok n, out) ∧ out.size = dst.size ∧
      LwwValid (out.toList.take n.toNat) ∧
      lwwOf (out.toList.take n.toNat) = (lwwSetLattice UInt64).join (lwwOf a.toList) (lwwOf b.toList) ∧
      out.toList.drop n.toNat = dst.toList.drop n.toNat :=
  lwwset_merge_refines dst a b hd ha hb (lwwset_valid_true a ha fuel (by omega) va)
    (lwwset_valid_true b hb fuel (by omega) vb) hcap fuel hf

/-- **`dots_merge` on sources `dots_valid` accepts**: `Ok`, a live state
that `dots_valid`'s conditions hold of again (`DotsChecked`), and the
model's join. -/
theorem dots_merge_checked (dst a b : Array Dotted)
    (dst_vv dst_cloud a_vv a_cloud b_vv b_cloud : Array UInt64)
    (hd : dst.size < 2 ^ 32) (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hdc : dst_cloud.size < 2 ^ 32) (hac : a_cloud.size < 2 ^ 32) (hbc : b_cloud.size < 2 ^ 32)
    (hdv : dst_vv.size < 2 ^ 32) (hav : a_vv.size = dst_vv.size) (hbv : b_vv.size = dst_vv.size)
    (fuel : Nat) (hf : a.size + b.size + a_cloud.size + b_cloud.size + dst_vv.size + 1 < fuel)
    (va : dots_valid a a_vv a_cloud fuel = some true)
    (vb : dots_valid b b_vv b_cloud fuel = some true)
    (hcapE : (dotsJoinState (stateOf a a_vv a_cloud) (stateOf b b_vv b_cloud)).entries.length ≤ dst.size)
    (hcapC : (gsetUnion a_cloud.toList b_cloud.toList).length ≤ dst_cloud.size) :
    ∃ s out out_vv out_cloud,
      dots_merge dst dst_vv dst_cloud a a_vv a_cloud b b_vv b_cloud fuel =
        some (.Ok s, out, out_vv, out_cloud) ∧
      DotsChecked (liveState out s.count out_vv out_cloud s.cloud) ∧
      dotsOf (liveState out s.count out_vv out_cloud s.cloud) =
        DotStore.join (dotsOf (stateOf a a_vv a_cloud)) (dotsOf (stateOf b b_vv b_cloud)) := by
  have ca := dots_valid_true a a_vv a_cloud ha (by omega) hac fuel (by omega) va
  have cb := dots_valid_true b b_vv b_cloud hb (by omega) hbc fuel (by omega) vb
  obtain ⟨s, out, out_vv, out_cloud, heq, _, _, _, _, hlive, _, hjoin⟩ :=
    dots_merge_refines dst a b dst_vv dst_cloud a_vv a_cloud b_vv b_cloud hd ha hb hdc hac hbc hdv hav
      hbv ca.1 cb.1 hcapE hcapC fuel hf
  refine ⟨s, out, out_vv, out_cloud, heq, ?_, hjoin⟩
  rw [hlive]
  exact dotsJoinState_checked _ _ ca cb (by show a_vv.size = b_vv.size; rw [hav, hbv])

end Oak.Stdlib.Crdt.MutatorRefinement
