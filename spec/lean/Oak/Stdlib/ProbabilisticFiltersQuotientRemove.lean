import Std.Tactic.BVDecide
import Oak.Stdlib.ProbabilisticFiltersQuotientReframe

/-!
# Oak.Stdlib.ProbabilisticFiltersQuotientRemove — delete keeps the invariant

Continues `ProbabilisticFiltersQuotientInvariant.lean` and
`ProbabilisticFiltersQuotientReframe.lean` over the same extraction
(`ProbabilisticFiltersExtracted.lean`, from
`stdlib/probabilistic/filters_quotient.oak`), subject to the
extractor/compiler correspondence of `docs/spec/95-extraction.md`.

## `quotient_remove` on a state satisfying the invariant

`quotient_remove_correct`: for a valid configuration, adequate storage,
`QfRep storage cfg total M` and fuel at least `2 * slots + 2`,

* if `0 < M (qfQuot cfg hash) (qfRem cfg hash)`, `quotient_remove` returns
  `.Ok true` and the new storage is adequate and satisfies
  `QfRep _ cfg (total - 1) M'`, where `M'` is `M` minus one copy of
  `(qfQuot cfg hash, qfRem cfg hash)` (`quotient_remove_present`);
* if `M (qfQuot cfg hash) (qfRem cfg hash) = 0`, it returns `.NotPresent`
  and the storage unchanged (`quotient_remove_absent`).

With `quotient_remove_invalid` and `quotient_remove_short` of
`ProbabilisticFiltersQuotientLaws.lean` every outcome of `quotient_remove`
on a state satisfying the invariant is covered. Consequences:

* `quotient_remove_not_present_iff`: the call returns `.NotPresent` with
  the storage unchanged exactly when the fingerprint is absent;
* `quotient_remove_ok`: the outcome as the hypothesis (a call that answers
  `.Ok true` found the fingerprint and returns a state satisfying the
  invariant with one copy fewer);
* `quotient_remove_preserves_other`: after a successful removal,
  `quotient_contains` of a key with a different fingerprint answers what it
  answered before.

## The proof

In one frame (any empty slot `z`; a removal fills no slot, so no frame has
to be picked):

* `shift_out_loop`, `shift_out_spec`: `quotient_shift_out` cell by cell, by
  induction over the extracted loop. From the removed slot, the entries up
  to the first slot that is empty or starts a cluster move one slot left
  as `mv`: remainder and `is_continuation` kept, `is_occupied` taken from
  the destination slot, `is_shifted` cleared exactly when the entry starts
  a run whose owner (found by the inner scan over `is_occupied`, the code
  of `rs_loop4`) is the destination slot; the last slot is zeroed; nothing
  else changes. The `sp == at` exit is not taken.
* `layout_delete`: a table that relates to a layout in that way is the
  layout with one index deleted (`del`, `delP`); `mult_del`: its multiset
  is the old one minus that fingerprint.
* `remove_code`, `remove_code_absent`: `quotient_remove` as straight-line
  code over what `quotient_run_start`, `quotient_find` and
  `quotient_shift_out` return; `fixup` is the adjustment of the slot of a
  removed run head (the new head loses `is_continuation`, and
  `is_shifted` when it is in its canonical slot).
* `remove_table`, `remove_frame`: the lookup finds the first fingerprint of
  the run with the key's remainder (`run_start_spec`, `find_spec`), the
  occupied bit of the quotient is cleared exactly when the run had one
  entry, and the resulting table satisfies the hypotheses of
  `layout_delete`.
* `qfRep_of_frame` (re-framing) turns the layout in that one frame into
  `QfRep`.

## Histories of additions and removals

`qfRun` is a hand-written driver (not extracted): `quotient_add` or
`quotient_remove` for each operation of a list in turn, defined only when
every call answers `.Ok true`. `qfAdds` and `qfRemoves` count the
additions and removals of a history that have a given fingerprint.

* `qfRun_rep`: from a state representing `M`, the final state satisfies
  the invariant and represents `M'` with
  `M' q r + qfRemoves q r = M q r + qfAdds q r` for every fingerprint, and
  its size plus the number of removals is the old size plus the number of
  additions;
* `qfRun_contains`: `quotient_contains` on the final state answers `true`
  exactly when `qfRemoves < M + qfAdds` at the key's fingerprint;
* `qfRun_no_false_negatives`: a key whose fingerprint was added more often
  than it was removed is found;
* `qfRun_reset_contains`: after `quotient_reset` and any successful
  history, a key is found exactly when its fingerprint was added more
  often than removed;
* `qfRun_reset_balanced` (with `qfRep_zero_slots`): after `quotient_reset`
  and a successful history with as many removals as additions, every slot
  and the stored count are zero.

These count by fingerprint, not by key: two keys with the same quotient
and remainder are one fingerprint, and removing either removes a copy.

## Not proved here

* The canonical-layout claim as an equation between storages for a
  non-empty multiset (two histories with the same multiset leave identical
  slots) is in `ProbabilisticFiltersQuotientCanonical.lean`
  (`qfRep_canonical`, `qfRun_reset_history_independent`), and
  `quotient_sized` in `ProbabilisticFiltersSizingLaws.lean`. The
  false-positive rate is not treated.
* That a history succeeds: `qfRun` assumes every call answered `.Ok true`
  (an addition does when the stored count is below `slots - 1`, a removal
  when the fingerprint is present; `quotient_add_correct`,
  `quotient_remove_correct`).
-/

namespace Oak.Stdlib.ProbabilisticFilters.QuotientRemove

open Oak.Stdlib.ProbabilisticFilters
open Oak.Stdlib.ProbabilisticFilters.QuotientInvariant
open Oak.Stdlib.ProbabilisticFilters.QuotientReframe

/-! ## `quotient_shift_out`, cell by cell -/

section ShiftOut

variable {cfg : Quotient} {n z : Nat}

theorem so_loop2_eq : ∀ (fuel : Nat) (t : Array UInt16) (mk b : UInt32),
    quotient_shift_out.loop2 t mk b fuel = quotient_run_start_view.loop4 t mk b fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro t mk b
    simp only [quotient_shift_out.loop2, quotient_run_start_view.loop4, ih]

/-- The entry `quotient_shift_out` writes one slot left: `next` moved into
the slot that held `curr`. `is_occupied` stays with the slot; `is_shifted`
is cleared when `next` starts a run whose owner is this slot (`hit`). -/
def mv (next curr : UInt16) (hit : Bool) : UInt16 :=
  if curr &&& 1 = 0 then next &&& (1 ^^^ 65535)
  else if next &&& 2 = 0 ∧ hit = true then (next &&& (4 ^^^ 65535)) ||| 1
  else next ||| 1

theorem mv_free (next curr : UInt16) (hit : Bool) (h : curr &&& 1 = 0) :
    mv next curr hit = next &&& (1 ^^^ 65535) := by
  unfold mv; rw [if_pos h]

theorem mv_keep (next curr : UInt16) (hit : Bool) (h : curr &&& 1 ≠ 0)
    (h2 : ¬ (next &&& 2 = 0 ∧ hit = true)) : mv next curr hit = next ||| 1 := by
  unfold mv; rw [if_neg h, if_neg h2]

theorem mv_clear (next curr : UInt16) (h : curr &&& 1 ≠ 0) (h2 : next &&& 2 = 0) :
    mv next curr true = (next &&& (4 ^^^ 65535)) ||| 1 := by
  unfold mv; rw [if_neg h, if_pos ⟨h2, rfl⟩]

private theorem bv_free (v : UInt16) :
    (v &&& (1 ^^^ 65535)) >>> 3 = v >>> 3 ∧ (v &&& (1 ^^^ 65535)) &&& 1 = 0 ∧
    (v &&& (1 ^^^ 65535)) &&& 2 = v &&& 2 ∧ (v &&& (1 ^^^ 65535)) &&& 4 = v &&& 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

private theorem bv_keep (v c : UInt16) (h : c &&& 1 ≠ 0) :
    (v ||| 1) >>> 3 = v >>> 3 ∧ (v ||| 1) &&& 1 = c &&& 1 ∧
    (v ||| 1) &&& 2 = v &&& 2 ∧ (v ||| 1) &&& 4 = v &&& 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

private theorem bv_clear (v c : UInt16) (h : c &&& 1 ≠ 0) :
    ((v &&& (4 ^^^ 65535)) ||| 1) >>> 3 = v >>> 3 ∧ ((v &&& (4 ^^^ 65535)) ||| 1) &&& 1 = c &&& 1 ∧
    ((v &&& (4 ^^^ 65535)) ||| 1) &&& 2 = v &&& 2 ∧ ((v &&& (4 ^^^ 65535)) ||| 1) &&& 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

/-- The bits of a moved entry. -/
theorem mv_facts (next curr : UInt16) (hit : Bool) :
    mv next curr hit >>> 3 = next >>> 3 ∧ mv next curr hit &&& 1 = curr &&& 1 ∧
    mv next curr hit &&& 2 = next &&& 2 ∧
    (mv next curr hit &&& 4 ≠ 0 ↔
      (next &&& 4 ≠ 0 ∧ ¬ (curr &&& 1 ≠ 0 ∧ next &&& 2 = 0 ∧ hit = true))) := by
  by_cases h : curr &&& 1 = 0
  · rw [mv_free _ _ _ h]
    obtain ⟨a, b, c, d⟩ := bv_free next
    refine ⟨a, by rw [b, h], c, ?_⟩
    rw [d]; exact ⟨fun hh => ⟨hh, fun hx => hx.1 h⟩, fun hh => hh.1⟩
  · by_cases h2 : next &&& 2 = 0 ∧ hit = true
    · obtain ⟨h2a, rfl⟩ := h2
      rw [mv_clear _ _ h h2a]
      obtain ⟨a, b, c, d⟩ := bv_clear next curr h
      refine ⟨a, b, c, ?_⟩
      rw [d]; exact ⟨fun hh => absurd rfl hh, fun hh => absurd ⟨h, h2a, rfl⟩ hh.2⟩
    · rw [mv_keep _ _ _ h h2]
      obtain ⟨a, b, c, d⟩ := bv_keep next curr h
      refine ⟨a, b, c, ?_⟩
      rw [d]; exact ⟨fun hh => ⟨hh, fun hx => h2 hx.2⟩, fun hh => hh.1⟩

/-- One iteration of `quotient_shift_out`'s loop that moves an entry: `w` is
the owner offset before, `w'` after (the next occupied offset when the
moved entry starts a run). -/
theorem so_step (F : Frame cfg n z) (st : Array UInt16) (a o w w' f : Nat) (hit : Bool)
    (hm0 : cell st n z (o + 1) &&& 7 ≠ 0) (hm1 : cell st n z (o + 1) &&& 7 ≠ 1)
    (hat : slotU n z (o + 1) ≠ slotU n z a)
    (hw : (cell st n z (o + 1) &&& 2 ≠ 0 ∧ w' = w) ∨
      (cell st n z (o + 1) &&& 2 = 0 ∧
        quotient_run_start_view.loop4 st (qfSlots cfg - 1) (slotU n z (w + 1)) f =
          some (slotU n z w') ∧
        (slotU n z w' == slotU n z o) = hit)) :
    quotient_shift_out.loop1 st (qfSlots cfg - 1) (slotU n z a) (slotU n z o) (cell st n z o)
        (slotU n z (o + 1)) (slotU n z w) true (f + 1) =
      quotient_shift_out.loop1
        (st.setIfInBounds (slotU n z o).toNat (mv (cell st n z (o + 1)) (cell st n z o) hit))
        (qfSlots cfg - 1) (slotU n z a) (slotU n z (o + 1)) (cell st n z (o + 1))
        (slotU n z (o + 1 + 1)) (slotU n z w') true f := by
  have hb0 : (cell st n z (o + 1) &&& 7 == 0) = false := beq_eq_false_iff_ne.mpr hm0
  have hb1 : (cell st n z (o + 1) &&& 7 == 1) = false := beq_eq_false_iff_ne.mpr hm1
  have hb2 : (slotU n z (o + 1) == slotU n z a) = false := beq_eq_false_iff_ne.mpr hat
  rw [quotient_shift_out.loop1]
  rcases hw with ⟨hc, rfl⟩ | ⟨hc, h4, hhit⟩
  · have hcb : (cell st n z (o + 1) &&& 2 == 0) = false := beq_eq_false_iff_ne.mpr hc
    by_cases hocc : cell st n z o &&& 1 = 0
    · have hob : (cell st n z o &&& 1 != 0) = false := by rw [hocc]; rfl
      simp only [↓reduceIte, cell_slot F, QF_META, QF_OCCUPIED, QF_CONTINUATION, hb0, hb1, hb2,
        hcb, hob, Bool.or_self, Bool.false_eq_true, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, slot_next F]
      rw [mv_free _ _ _ hocc]
    · have hob : (cell st n z o &&& 1 != 0) = true := bne_iff_ne.mpr hocc
      simp only [↓reduceIte, cell_slot F, QF_META, QF_OCCUPIED, QF_CONTINUATION, hb0, hb1, hb2,
        hcb, hob, Bool.or_self, Bool.false_eq_true, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, slot_next F]
      rw [mv_keep _ _ _ hocc (fun h => hc h.1)]
  · have hcb : (cell st n z (o + 1) &&& 2 == 0) = true := beq_iff_eq.mpr hc
    by_cases hocc : cell st n z o &&& 1 = 0
    · have hob : (cell st n z o &&& 1 != 0) = false := by rw [hocc]; rfl
      simp only [↓reduceIte, cell_slot F, QF_META, QF_OCCUPIED, QF_CONTINUATION, hb0, hb1, hb2,
        hcb, hob, Bool.or_self, Bool.false_eq_true, Bool.false_and, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, slot_next F, so_loop2_eq, h4]
      rw [mv_free _ _ _ hocc]
    · have hob : (cell st n z o &&& 1 != 0) = true := bne_iff_ne.mpr hocc
      cases hit with
      | false =>
        simp only [↓reduceIte, cell_slot F, QF_META, QF_OCCUPIED, QF_CONTINUATION, hb0, hb1, hb2,
          hcb, hob, hhit, Bool.or_self, Bool.false_eq_true, Bool.and_false, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, slot_next F, so_loop2_eq, h4]
        rw [mv_keep _ _ _ hocc (fun h => absurd h.2 (by decide))]
      | true =>
        simp only [↓reduceIte, cell_slot F, QF_META, QF_OCCUPIED, QF_CONTINUATION, QF_SHIFTED,
          hb0, hb1, hb2, hcb, hob, hhit, Bool.or_self, Bool.false_eq_true, Bool.and_self,
          Option.pure_def, Option.bind_eq_bind, Option.bind_some, slot_next F, so_loop2_eq, h4]
        rw [mv_clear _ _ hocc hc]

/-- `quotient_shift_out`'s loop from offset `o`, with `d` shifted entries
after it before the first slot that is empty or starts a cluster. `own t` is
the quotient offset of the run that the entry at offset `o + t` belongs to:
it stays when the next entry is a continuation and moves to the next
occupied offset when the next entry starts a run. Each of the `d` entries
moves one slot left as `mv`, the last of their slots is zeroed, and nothing
else changes. -/
theorem shift_out_loop (F : Frame cfg n z) (a : Nat) (ha1 : 1 ≤ a) :
    ∀ (d : Nat) (own : Nat → Nat) (st : Array UInt16) (o fuel : Nat),
    a ≤ o → o + d < n → n ≤ st.size → n + d + 2 ≤ fuel →
    (∀ t, t < d → cell st n z (o + t + 1) &&& 7 ≠ 0 ∧ cell st n z (o + t + 1) &&& 7 ≠ 1) →
    (cell st n z (o + d + 1) &&& 7 = 0 ∨ cell st n z (o + d + 1) &&& 7 = 1) →
    (∀ t, t < d → cell st n z (o + t + 1) &&& 2 ≠ 0 → own (t + 1) = own t) →
    (∀ t, t < d → cell st n z (o + t + 1) &&& 2 = 0 →
      own t < own (t + 1) ∧ own (t + 1) < n ∧ cell st n z (own (t + 1)) &&& 1 ≠ 0 ∧
        ∀ x, own t < x → x < own (t + 1) → cell st n z x &&& 1 = 0) →
    ∃ st' s' c' sp' w',
      quotient_shift_out.loop1 st (qfSlots cfg - 1) (slotU n z a) (slotU n z o) (cell st n z o)
          (slotU n z (o + 1)) (slotU n z (own 0)) true fuel = some (st', s', c', sp', w', false) ∧
      st'.size = st.size ∧
      (∀ t, t < d → cell st' n z (o + t) =
        mv (cell st n z (o + t + 1)) (cell st n z (o + t)) (decide (own (t + 1) = o + t))) ∧
      cell st' n z (o + d) = 0 ∧
      (∀ o', o' < n → (o' < o ∨ o + d < o') → cell st' n z o' = cell st n z o') ∧
      (∀ i, n ≤ i → st'.getD i 0 = st.getD i 0) := by
  intro d
  induction d with
  | zero =>
    intro own st o fuel hao hon hsz hf _ hstop _ _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    have hb : ((cell st n z (o + 1) &&& 7 == 0) || (cell st n z (o + 1) &&& 7 == 1)) = true := by
      rcases hstop with h | h
      · have h' : cell st n z (o + 1) &&& 7 = 0 := h
        rw [h']; rfl
      · have h' : cell st n z (o + 1) &&& 7 = 1 := h
        rw [h']; rfl
    refine ⟨st.setIfInBounds (slotU n z o).toNat 0, slotU n z o, cell st n z o,
      slotU n z (o + 1), slotU n z (own 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [quotient_shift_out.loop1]
      simp only [↓reduceIte, cell_slot F, QF_META, QF_OCCUPIED, hb, Bool.true_or, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
      rw [quotient_shift_out.loop1]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    · rw [Array.size_setIfInBounds]
    · intro t ht; omega
    · exact cell_set_eq F st o 0 hsz
    · intro o' ho' hne
      exact cell_set_ne F st o o' 0 (by omega) ho' (by omega)
    · intro i hi; exact tail_set F st o 0 i hi
  | succ d ih =>
    intro own st o fuel hao hon hsz hf hcont hstop hownc hownh
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h0 : cell st n z (o + 1) &&& 7 ≠ 0 ∧ cell st n z (o + 1) &&& 7 ≠ 1 := hcont 0 (by omega)
    have hat : slotU n z (o + 1) ≠ slotU n z a := fun h =>
      slot_ne F a (o + 1) ha1 (by omega) (by omega) h.symm
    have step : quotient_shift_out.loop1 st (qfSlots cfg - 1) (slotU n z a) (slotU n z o)
        (cell st n z o) (slotU n z (o + 1)) (slotU n z (own 0)) true (f + 1) =
      quotient_shift_out.loop1
        (st.setIfInBounds (slotU n z o).toNat
          (mv (cell st n z (o + 1)) (cell st n z o) (decide (own 1 = o))))
        (qfSlots cfg - 1) (slotU n z a) (slotU n z (o + 1)) (cell st n z (o + 1))
        (slotU n z (o + 1 + 1)) (slotU n z (own 1)) true f := by
      apply so_step F st a o (own 0) (own 1) f _ h0.1 h0.2 hat
      by_cases hc : cell st n z (o + 1) &&& 2 = 0
      · obtain ⟨h1, h2, h3, h4⟩ : own 0 < own 1 ∧ own 1 < n ∧ cell st n z (own 1) &&& 1 ≠ 0 ∧
            ∀ x, own 0 < x → x < own 1 → cell st n z x &&& 1 = 0 := hownh 0 (by omega) hc
        have hscan := rs_loop4 F st (own 1 - own 0 - 1) (own 0 + 1) f
          (fun t ht => h4 _ (by omega) (by omega))
          (by rw [show own 0 + 1 + (own 1 - own 0 - 1) = own 1 by omega]; exact h3) (by omega)
        rw [show own 0 + 1 + (own 1 - own 0 - 1) = own 1 by omega] at hscan
        refine Or.inr ⟨hc, hscan, ?_⟩
        by_cases he : own 1 = o
        · rw [he, beq_self_eq_true, decide_eq_true rfl]
        · rw [beq_eq_false_iff_ne.mpr (fun h => he (slot_inj F _ _ h2 (by omega) h)),
            decide_eq_false he]
      · exact Or.inl ⟨hc, hownc 0 (by omega) hc⟩
    obtain ⟨st1, hst1⟩ : ∃ st1, st1 = st.setIfInBounds (slotU n z o).toNat
        (mv (cell st n z (o + 1)) (cell st n z o) (decide (own 1 = o))) := ⟨_, rfl⟩
    rw [← hst1] at step
    have hc1 : ∀ o', o' ≤ n → o' ≠ o → cell st1 n z o' = cell st n z o' := fun o' h1 h2 => by
      by_cases hn : o' = n
      · subst hn
        rw [cell_wrap, cell_wrap, hst1]
        exact cell_set_ne F st o 0 _ (by omega) (by omega) (by omega)
      · rw [hst1]; exact cell_set_ne F st o o' _ (by omega) (by omega) (by omega)
    have hocc1 : ∀ x, x < n → cell st1 n z x &&& 1 = cell st n z x &&& 1 := by
      intro x hx
      by_cases hxo : x = o
      · rw [hxo, hst1, cell_set_eq F st o _ hsz]; exact (mv_facts _ _ _).2.1
      · rw [hc1 x (by omega) hxo]
    have hsz1 : st1.size = st.size := by rw [hst1, Array.size_setIfInBounds]
    obtain ⟨st', s', c', sp', w', hrun, hsz', hmid, hend, hout, htail⟩ :=
      ih (fun t => own (t + 1)) st1 (o + 1) f (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by
          rw [hc1 _ (by omega) (by omega), show o + 1 + t + 1 = o + (t + 1) + 1 by omega]
          exact hcont (t + 1) (by omega))
        (by
          rw [hc1 _ (by omega) (by omega), show o + 1 + d + 1 = o + (d + 1) + 1 by omega]
          exact hstop)
        (fun t ht hc => by
          rw [hc1 _ (by omega) (by omega), show o + 1 + t + 1 = o + (t + 1) + 1 by omega] at hc
          exact hownc (t + 1) (by omega) hc)
        (fun t ht hc => by
          rw [hc1 _ (by omega) (by omega), show o + 1 + t + 1 = o + (t + 1) + 1 by omega] at hc
          obtain ⟨h1, h2, h3, h4⟩ := hownh (t + 1) (by omega) hc
          exact ⟨h1, h2, by rw [hocc1 _ h2]; exact h3, fun x hx1 hx2 => by
            rw [hocc1 x (by omega)]; exact h4 x hx1 hx2⟩)
    rw [hc1 (o + 1) (by omega) (by omega)] at hrun
    refine ⟨st', s', c', sp', w', by rw [step]; exact hrun, by omega, ?_, ?_, ?_, ?_⟩
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        show cell st' n z o = mv (cell st n z (o + 1)) (cell st n z o) (decide (own 1 = o))
        rw [hout o (by omega) (Or.inl (by omega)), hst1]
        exact cell_set_eq F st o _ hsz
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have := hmid t' (by omega)
        rw [hc1 _ (by omega) (by omega), hc1 _ (by omega) (by omega)] at this
        rw [show o + (t' + 1) = o + 1 + t' by omega]
        exact this
    · rw [show o + (d + 1) = o + 1 + d by omega]; exact hend
    · intro o' ho' hne
      rw [hout o' ho' (by omega)]
      exact hc1 o' (by omega) (by omega)
    · intro i hi
      rw [htail i hi, hst1]
      exact tail_set F st o _ i hi

/-- `quotient_shift_out` from offset `o` with owner offset `own 0`: the
statement of `shift_out_loop` for the whole call. -/
theorem shift_out_spec (F : Frame cfg n z) (d : Nat) (own : Nat → Nat) (st : Array UInt16)
    (o fuel : Nat) (ho1 : 1 ≤ o) (hon : o + d < n) (hsz : n ≤ st.size) (hf : n + d + 2 ≤ fuel)
    (hcont : ∀ t, t < d →
      cell st n z (o + t + 1) &&& 7 ≠ 0 ∧ cell st n z (o + t + 1) &&& 7 ≠ 1)
    (hstop : cell st n z (o + d + 1) &&& 7 = 0 ∨ cell st n z (o + d + 1) &&& 7 = 1)
    (hownc : ∀ t, t < d → cell st n z (o + t + 1) &&& 2 ≠ 0 → own (t + 1) = own t)
    (hownh : ∀ t, t < d → cell st n z (o + t + 1) &&& 2 = 0 →
      own t < own (t + 1) ∧ own (t + 1) < n ∧ cell st n z (own (t + 1)) &&& 1 ≠ 0 ∧
        ∀ x, own t < x → x < own (t + 1) → cell st n z x &&& 1 = 0) :
    ∃ st', quotient_shift_out st (qfSlots cfg - 1) (slotU n z o) (slotU n z (own 0)) fuel =
        some ((), st') ∧
      st'.size = st.size ∧
      (∀ t, t < d → cell st' n z (o + t) =
        mv (cell st n z (o + t + 1)) (cell st n z (o + t)) (decide (own (t + 1) = o + t))) ∧
      cell st' n z (o + d) = 0 ∧
      (∀ o', o' < n → (o' < o ∨ o + d < o') → cell st' n z o' = cell st n z o') ∧
      (∀ i, n ≤ i → st'.getD i 0 = st.getD i 0) := by
  obtain ⟨st', s', c', sp', w', hrun, rest⟩ :=
    shift_out_loop F o ho1 d own st o fuel (Nat.le_refl _) hon hsz hf hcont hstop hownc hownh
  refine ⟨st', ?_, rest⟩
  unfold quotient_shift_out
  simp only [cell_slot F, slot_next F, hrun, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]

end ShiftOut

/-! ## Deleting a fingerprint from a layout -/

section Delete

/-- `f` with index `k` deleted. -/
def del {α : Type} (f : Nat → α) (k i : Nat) : α := if i < k then f i else f (i + 1)

/-- The positions after deleting an index whose cluster tail ends before
index `kend`: the entries before `kend - 1` keep their offsets (each moved
entry takes the offset of its predecessor), the rest keep their own. -/
def delP (P : Nat → Nat) (kend i : Nat) : Nat := if i + 1 < kend then P i else P (i + 1)

theorem del_lt {α : Type} (f : Nat → α) (k i : Nat) (h : i < k) : del f k i = f i := by
  unfold del; rw [if_pos h]

theorem del_ge {α : Type} (f : Nat → α) (k i : Nat) (h : ¬ i < k) : del f k i = f (i + 1) := by
  unfold del; rw [if_neg h]

theorem delP_lt (P : Nat → Nat) (kend i : Nat) (h : i + 1 < kend) : delP P kend i = P i := by
  unfold delP; rw [if_pos h]

theorem delP_ge (P : Nat → Nat) (kend i : Nat) (h : ¬ i + 1 < kend) :
    delP P kend i = P (i + 1) := by
  unfold delP; rw [if_neg h]

private theorem bits_zero' (v : UInt16) (h1 : v >>> 3 = 0) (h2 : v &&& 4 = 0) (h3 : v &&& 2 = 0)
    (h4 : v &&& 1 = 0) : v = 0 := by
  bv_decide (config := { timeout := 120 })

/-- **Deletion from a layout.** Fingerprint `kk` is removed; the entries
`kk < i < kend` are the rest of its cluster (shifted, contiguous), and
`kend` is in its canonical slot or past the end. If `st'` agrees with `st`
outside the offsets `P kk … P (kend - 1)` in everything but `is_occupied`,
has `is_occupied` exactly at the quotient offsets of the other fingerprints,
is zero at `P (kend - 1)`, and holds each entry of the cluster tail one slot
left with `is_continuation` cleared on the new head of the run and
`is_shifted` cleared on an entry that reaches its canonical slot, then
`st'` is the layout of the fingerprints with index `kk` deleted. -/
theorem layout_delete {st st' : Array UInt16} {n z m : Nat} {Q P : Nat → Nat} {R : Nat → UInt16}
    (L : Layout st n z (m + 1) Q P R) (kk kend : Nat) (hkk : kk < kend) (hkend : kend ≤ m + 1)
    (hblock : ∀ i, kk < i → i < kend → P i = P (i - 1) + 1 ∧ P i ≠ Q i)
    (hstopk : kend < m + 1 → P kend = Q kend)
    (hout_rem : ∀ o, o < n → (o < P kk ∨ P (kend - 1) < o) →
      cell st' n z o >>> 3 = cell st n z o >>> 3)
    (hout_cont : ∀ o, o < n → (o < P kk ∨ P (kend - 1) < o) →
      cell st' n z o &&& 2 = cell st n z o &&& 2)
    (hout_sh : ∀ o, o < n → (o < P kk ∨ P (kend - 1) < o) →
      cell st' n z o &&& 4 = cell st n z o &&& 4)
    (he0 : cell st' n z (P (kend - 1)) = 0)
    (hocc : ∀ o, o < n → o ≠ P (kend - 1) →
      (cell st' n z o &&& 1 ≠ 0 ↔ ∃ i, i < m + 1 ∧ i ≠ kk ∧ Q i = o))
    (hb_rem : ∀ i, kk < i → i < kend →
      cell st' n z (P (i - 1)) >>> 3 = cell st n z (P i) >>> 3)
    (hb_cont : ∀ i, kk < i → i < kend →
      (cell st' n z (P (i - 1)) &&& 2 ≠ 0 ↔
        (cell st n z (P i) &&& 2 ≠ 0 ∧ (i = kk + 1 → 0 < kk ∧ Q kk = Q (kk - 1)))))
    (hb_sh : ∀ i, kk < i → i < kend → (cell st' n z (P (i - 1)) &&& 4 ≠ 0 ↔ P (i - 1) ≠ Q i)) :
    Layout st' n z m (del Q kk) (delP P kend) (del R kk) := by
  have hold : ∀ i, i + 1 < m + 1 →
      (Q (i + 1) ≤ P i ∧ P (i + 1) = P i + 1) ∨ (P i < Q (i + 1) ∧ P (i + 1) = Q (i + 1)) := by
    intro i hi
    by_cases h : Q (i + 1) ≤ P i
    · exact Or.inl ⟨h, L.pstep_hi i hi h⟩
    · exact Or.inr ⟨by omega, L.pstep_lo i hi (by omega)⟩
  have hqp := L.q_le_p
  have hpl := L.plt
  have hpmono : ∀ i i', i < i' → i' < m + 1 → P i < P i' := L.p_lt
  have hQm : ∀ i i', i ≤ i' → i' < m + 1 → Q i ≤ Q i' := L.q_le
  have hblock' : ∀ i, kk ≤ i → i + 1 < kend → P (i + 1) = P i + 1 ∧ P (i + 1) ≠ Q (i + 1) :=
    fun i h1 h2 => by
      have := hblock (i + 1) (by omega) h2
      rwa [Nat.add_sub_cancel] at this
  have hblockP : ∀ i, kk ≤ i → i < kend → P i = P kk + (i - kk) := by
    intro i h1 h2
    have := contig_add P kk (kend - 1) (fun i h1 h2 => (hblock i h1 (by omega)).1) (i - kk)
      (by omega)
    rwa [show kk + (i - kk) = i by omega] at this
  have hzero_out : ∀ o, o < n → (o < P kk ∨ P (kend - 1) < o) → cell st n z o = 0 →
      cell st' n z o = 0 := by
    intro o ho hrg h0
    have hle := L.p_le kk (kend - 1) (by omega) (by omega)
    apply bits_zero'
    · rw [hout_rem o ho hrg, h0]; rfl
    · rw [hout_sh o ho hrg, h0]; rfl
    · rw [hout_cont o ho hrg, h0]; rfl
    · apply Classical.byContradiction; intro hne
      obtain ⟨i, hi, -, hq⟩ := (hocc o ho (by omega)).mp hne
      have := (L.occ o ho).mpr ⟨i, hi, hq⟩
      rw [h0] at this; exact this rfl
  have hstep : ∀ i, i + 1 < m →
      (del Q kk (i + 1) ≤ delP P kend i ∧ delP P kend (i + 1) = delP P kend i + 1) ∨
      (delP P kend i < del Q kk (i + 1) ∧ delP P kend (i + 1) = del Q kk (i + 1)) := by
    intro i hi
    by_cases ha : i + 1 < kk
    · rw [del_lt Q kk (i + 1) ha, delP_lt P kend i (by omega), delP_lt P kend (i + 1) (by omega)]
      exact hold i (by omega)
    · rw [del_ge Q kk (i + 1) ha]
      by_cases hb : i + 1 = kk
      · rw [delP_lt P kend i (by omega)]
        by_cases hc : kk + 1 < kend
        · rw [delP_lt P kend (i + 1) (by omega)]
          have h1 := hold i (by omega)
          have h2 := hold (i + 1) (by omega)
          have h3 := hblock' (i + 1) (by omega) (by omega)
          have h4 := L.qmono (i + 1) (by omega)
          omega
        · rw [delP_ge P kend (i + 1) (by omega)]
          have h5 := hstopk (by omega)
          rw [show kend = i + 1 + 1 by omega] at h5
          have h6 := hpmono i (i + 1) (by omega) (by omega)
          have h7 := hpmono (i + 1) (i + 1 + 1) (by omega) (by omega)
          omega
      · by_cases hc1 : i + 2 < kend
        · rw [delP_lt P kend i (by omega), delP_lt P kend (i + 1) (by omega)]
          have h1 := hblock' i (by omega) (by omega)
          have h2 := hblock' (i + 1) (by omega) (by omega)
          have h3 := hold (i + 1) (by omega)
          omega
        · by_cases hc2 : i + 2 = kend
          · rw [delP_lt P kend i (by omega), delP_ge P kend (i + 1) (by omega)]
            have h5 := hstopk (by omega)
            rw [show kend = i + 1 + 1 by omega] at h5
            have h6 := hpmono i (i + 1 + 1) (by omega) (by omega)
            omega
          · rw [delP_ge P kend i (by omega), delP_ge P kend (i + 1) (by omega)]
            exact hold (i + 1) (by omega)
  have hn0 : 0 < n := by have := hpl kk (by omega); omega
  constructor
  · exact hzero_out 0 hn0
      (Or.inl (by have := L.qpos kk (by omega); have := hqp kk (by omega); omega)) L.zero
  · intro i hi
    by_cases h : i < kk
    · rw [del_lt _ _ _ h]; exact L.qpos i (by omega)
    · rw [del_ge _ _ _ h]; exact L.qpos (i + 1) (by omega)
  · intro i hi
    by_cases h : i + 1 < kend
    · rw [delP_lt _ _ _ h]; exact hpl i (by omega)
    · rw [delP_ge _ _ _ h]; exact hpl (i + 1) (by omega)
  · intro i hi
    by_cases h1 : i + 1 < kk
    · rw [del_lt Q kk i (by omega), del_lt Q kk (i + 1) h1]; exact L.qmono i (by omega)
    · by_cases h2 : i < kk
      · rw [del_lt Q kk i h2, del_ge Q kk (i + 1) h1]
        exact hQm i (i + 1 + 1) (by omega) (by omega)
      · rw [del_ge Q kk i h2, del_ge Q kk (i + 1) h1]; exact L.qmono (i + 1) (by omega)
  · intro i hi hq
    by_cases h1 : i + 1 < kk
    · rw [del_lt Q kk i (by omega), del_lt Q kk (i + 1) h1] at hq
      rw [del_lt R kk i (by omega), del_lt R kk (i + 1) h1]
      exact L.rmono i (by omega) hq
    · by_cases h2 : i < kk
      · rw [del_lt Q kk i h2, del_ge Q kk (i + 1) h1] at hq
        rw [del_lt R kk i h2, del_ge R kk (i + 1) h1]
        have a := L.qmono i (by omega)
        have b := L.qmono (i + 1) (by omega)
        exact UInt16.le_trans (L.rmono i (by omega) (by omega))
          (L.rmono (i + 1) (by omega) (by omega))
      · rw [del_ge Q kk i h2, del_ge Q kk (i + 1) h1] at hq
        rw [del_ge R kk i h2, del_ge R kk (i + 1) h1]
        exact L.rmono (i + 1) (by omega) hq
  · intro hm
    by_cases hk0 : 0 < kk
    · rw [delP_lt P kend 0 (by omega), del_lt Q kk 0 hk0]; exact L.p0 (by omega)
    · rw [del_ge Q kk 0 (by omega)]
      by_cases h1 : 0 + 1 < kend
      · rw [delP_lt P kend 0 h1]
        have hb := hblock' 0 (by omega) h1
        have ho := hold 0 (by omega)
        have h3 := L.p0 (by omega)
        have h4 := L.qmono 0 (by omega)
        omega
      · rw [delP_ge P kend 0 h1]
        have h5 := hstopk (by omega)
        rw [show kend = 0 + 1 by omega] at h5
        exact h5
  · intro i hi hq
    rcases hstep i hi with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · omega
  · intro i hi hq
    rcases hstep i hi with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  · intro i hi
    by_cases h1 : i + 1 < kend
    · rw [delP_lt P kend i h1]
      by_cases h2 : i < kk
      · rw [del_lt R kk i h2,
          hout_rem _ (hpl i (by omega)) (Or.inl (hpmono i kk h2 (by omega)))]
        exact L.rem i (by omega)
      · rw [del_ge R kk i h2]
        have := hb_rem (i + 1) (by omega) h1
        rw [Nat.add_sub_cancel] at this
        rw [this]; exact L.rem (i + 1) (by omega)
    · rw [delP_ge P kend i h1, del_ge R kk i (by omega),
        hout_rem _ (hpl (i + 1) (by omega))
          (Or.inr (hpmono (kend - 1) (i + 1) (by omega) (by omega)))]
      exact L.rem (i + 1) (by omega)
  · intro i hi
    by_cases h1 : i + 1 < kend
    · rw [delP_lt P kend i h1]
      by_cases h2 : i < kk
      · rw [del_lt Q kk i h2,
          hout_cont _ (hpl i (by omega)) (Or.inl (hpmono i kk h2 (by omega))),
          L.cont i (by omega)]
        by_cases h0 : i = 0
        · constructor <;> (rintro ⟨h, _⟩; omega)
        · rw [del_lt Q kk (i - 1) (by omega)]
      · rw [del_ge Q kk i h2]
        have := hb_cont (i + 1) (by omega) h1
        rw [Nat.add_sub_cancel] at this
        rw [this, L.cont (i + 1) (by omega), Nat.add_sub_cancel]
        by_cases hik : i = kk
        · subst hik
          by_cases h0 : i = 0
          · constructor
            · rintro ⟨_, h⟩; have := h rfl; omega
            · rintro ⟨h, _⟩; omega
          · rw [del_lt Q i (i - 1) (by omega)]
            have a := L.qmono (i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at a
            have b := L.qmono i (by omega)
            constructor
            · rintro ⟨⟨_, h⟩, h'⟩; have := h' rfl; exact ⟨by omega, by omega⟩
            · rintro ⟨_, h⟩; exact ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
        · rw [del_ge Q kk (i - 1) (by omega), show i - 1 + 1 = i by omega]
          constructor
          · rintro ⟨⟨_, h⟩, _⟩; exact ⟨by omega, h⟩
          · rintro ⟨_, h⟩; exact ⟨⟨by omega, h⟩, fun hh => by omega⟩
    · rw [delP_ge P kend i h1, del_ge Q kk i (by omega),
        hout_cont _ (hpl (i + 1) (by omega))
          (Or.inr (hpmono (kend - 1) (i + 1) (by omega) (by omega))),
        L.cont (i + 1) (by omega), Nat.add_sub_cancel]
      by_cases hik : i = kk
      · subst hik
        have h5 := hstopk (by omega)
        rw [show kend = i + 1 by omega] at h5
        have h6 := hpmono i (i + 1) (by omega) (by omega)
        have h7 := hqp i (by omega)
        constructor
        · rintro ⟨_, h⟩; omega
        · rintro ⟨h0, h⟩
          exfalso
          rw [del_lt Q i (i - 1) (by omega)] at h
          have a := L.qmono (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at a
          omega
      · rw [del_ge Q kk (i - 1) (by omega), show i - 1 + 1 = i by omega]
        constructor
        · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
        · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
  · intro i hi
    by_cases h1 : i + 1 < kend
    · rw [delP_lt P kend i h1]
      by_cases h2 : i < kk
      · rw [del_lt Q kk i h2,
          hout_sh _ (hpl i (by omega)) (Or.inl (hpmono i kk h2 (by omega)))]
        exact L.shifted i (by omega)
      · rw [del_ge Q kk i h2]
        have := hb_sh (i + 1) (by omega) h1
        rw [Nat.add_sub_cancel] at this
        exact this
    · rw [delP_ge P kend i h1, del_ge Q kk i (by omega),
        hout_sh _ (hpl (i + 1) (by omega))
          (Or.inr (hpmono (kend - 1) (i + 1) (by omega) (by omega)))]
      exact L.shifted (i + 1) (by omega)
  · intro o ho
    have hidx : (∃ i, i < m + 1 ∧ i ≠ kk ∧ Q i = o) ↔ ∃ i, i < m ∧ del Q kk i = o := by
      constructor
      · rintro ⟨i, hi, hne, hq⟩
        by_cases h : i < kk
        · exact ⟨i, by omega, by rw [del_lt Q kk i h]; exact hq⟩
        · exact ⟨i - 1, by omega, by
            rw [del_ge Q kk (i - 1) (by omega), show i - 1 + 1 = i by omega]; exact hq⟩
      · rintro ⟨i, hi, hq⟩
        by_cases h : i < kk
        · rw [del_lt Q kk i h] at hq; exact ⟨i, by omega, by omega, hq⟩
        · rw [del_ge Q kk i h] at hq; exact ⟨i + 1, by omega, by omega, hq⟩
    by_cases hoe : o = P (kend - 1)
    · subst hoe
      rw [he0, ← hidx]
      constructor
      · intro h; exact absurd rfl h
      · rintro ⟨i, hi, hne, hq⟩
        exfalso
        by_cases hik : kend ≤ i
        · have a := hQm kend i hik hi
          have b := hstopk (by omega)
          have c := hpmono (kend - 1) kend (by omega) (by omega)
          omega
        · have a := L.p_le i (kend - 1) (by omega) (by omega)
          have b := hqp i hi
          have hi' : i = kend - 1 := by
            apply Classical.byContradiction; intro hx
            have := hpmono i (kend - 1) (by omega) (by omega); omega
          subst hi'
          have hb := hblock (kend - 1) (by omega) (by omega)
          omega
    · rw [hocc o ho hoe]; exact hidx
  · intro o ho hno
    by_cases hoe : o = P (kend - 1)
    · rw [hoe]; exact he0
    · have hrg : o < P kk ∨ P (kend - 1) < o := by
        apply Classical.byContradiction; intro hc
        have he := hblockP (kend - 1) (by omega) (by omega)
        have hi := hblockP (kk + (o - P kk)) (by omega) (by omega)
        exact hno (kk + (o - P kk)) (by omega) (by
          rw [delP_lt P kend _ (by omega)]; omega)
      apply hzero_out o ho hrg
      apply L.unused o ho
      intro i hi heq
      by_cases h1 : i < kk
      · exact hno i (by omega) (by rw [delP_lt P kend i (by omega)]; exact heq)
      · by_cases h2 : i < kend
        · have a := L.p_le kk i (by omega) hi
          have b := L.p_le i (kend - 1) (by omega) (by omega)
          omega
        · exact hno (i - 1) (by omega) (by
            rw [delP_ge P kend (i - 1) (by omega), show i - 1 + 1 = i by omega]; exact heq)

theorem ins_del {α : Type} (f : Nat → α) (k i : Nat) : ins (del f k) k (f k) i = f i := by
  rcases Nat.lt_trichotomy i k with h | h | h
  · rw [ins_lt _ _ _ _ h, del_lt _ _ _ h]
  · rw [h, ins_eq]
  · rw [ins_gt _ _ _ _ h, del_ge _ _ _ (by omega), show i - 1 + 1 = i by omega]

/-- Deleting a fingerprint takes one from its multiplicity and from no
other. -/
theorem mult_del (n z m : Nat) (Q : Nat → Nat) (R : Nat → UInt16) (kk : Nat) (hkk : kk ≤ m)
    (q' : UInt32) (r' : UInt16) :
    mult n z (m + 1) Q R q' r' = mult n z m (del Q kk) (del R kk) q' r' +
      (if decide ((z + Q kk) % n = q'.toNat ∧ R kk = r') then 1 else 0) := by
  rw [← mult_ins n z m (del Q kk) (del R kk) kk (Q kk) (R kk) hkk q' r']
  unfold mult
  apply cntP_congr
  intro i _
  rw [ins_del, ins_del]

end Delete

/-! ## `quotient_remove` -/

section Remove

private theorem bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private theorem ite_some' {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then some a else some b) = some (if c then a else b) := by
  split <;> rfl

/-- The fix-up `quotient_remove` applies to the slot of a removed run head:
the entry now there loses `is_continuation` (it is the new head) and, when
the slot is the run's canonical slot (`sq`), `is_shifted`. -/
def fixup (v : UInt16) (sq : Bool) : UInt16 :=
  if ((sq && ((if (v &&& 2 != 0) = true then v ^^^ 2 else v) &&& 2 == 0)) &&
      ((if (v &&& 2 != 0) = true then v ^^^ 2 else v) &&& (1 ||| 4) != 0)) = true then
    (if (v &&& 2 != 0) = true then v ^^^ 2 else v) &&& (4 ^^^ 65535)
  else (if (v &&& 2 != 0) = true then v ^^^ 2 else v)

/-- The storage `quotient_remove` returns, from the table `st3` that
`quotient_shift_out` leaves: the fix-up at slot `s` when the removed entry
was a run head, then the count, minus one, in the count cells. -/
def remOut (st3 : Array UInt16) (cfg : Quotient) (s q : UInt32) (head : Bool) : Array UInt16 :=
  let st4 := if head = true then st3.setIfInBounds s.toNat (fixup (st3.getD s.toNat 0) (s == q))
    else st3
  (st4.setIfInBounds (qfSlots cfg).toNat (((qfCount st4 cfg - 1) &&& 65535).toUInt16)).setIfInBounds
    (qfSlots cfg + 1).toNat (((qfCount st4 cfg - 1) >>> 16).toUInt16)

/-- `quotient_remove` on an occupied quotient whose lookup finds the
fingerprint, as straight-line code over what `quotient_run_start`,
`quotient_find` and `quotient_shift_out` return. -/
theorem remove_code (storage : Array UInt16) (cfg : Quotient) (hash : UInt64) (fuel : Nat)
    (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hocc : storage.getD (qfQuot cfg hash).toNat 0 &&& 1 ≠ 0)
    (start s : UInt32) (st2 st3 : Array UInt16)
    (hrs : quotient_run_start_view storage (qfSlots cfg - 1) (qfQuot cfg hash) fuel = some start)
    (hfind : quotient_find_view storage (qfSlots cfg - 1) start (qfRem cfg hash) fuel = some s)
    (hpres : ((storage.getD s.toNat 0 >>> 3 != qfRem cfg hash) ||
      ((s != start) && (storage.getD s.toNat 0 &&& 2 == 0))) = false)
    (hst2 : st2 = if ((storage.getD s.toNat 0 &&& 2 == 0) &&
        (storage.getD ((s + 1) &&& (qfSlots cfg - 1)).toNat 0 &&& 2 == 0)) = true then
        storage.setIfInBounds (qfQuot cfg hash).toNat
          (storage.getD (qfQuot cfg hash).toNat 0 &&& (1 ^^^ 65535))
      else storage)
    (hsh : quotient_shift_out st2 (qfSlots cfg - 1) s (qfQuot cfg hash) fuel = some ((), st3)) :
    quotient_remove storage cfg hash fuel =
      some (.Ok true, remOut st3 cfg s (qfQuot cfg hash) (storage.getD s.toNat 0 &&& 2 == 0)) := by
  have hg : ¬ (decide (storage.size.toUInt32 < qfSlots cfg + 2) = true) := by
    rw [decide_eq_true_eq]; exact had
  have hc : ¬ ((storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&& QF_OCCUPIED
      == 0) = true) := by
    rw [beq_iff_eq]; exact hocc
  have hrs' := run_start_eq _ _ _ _ _ hrs
  have hfind' := find_eq _ _ _ _ _ _ hfind
  unfold quotient_remove
  dsimp only
  rw [quotient_valid_true cfg fuel hv, bind_some', if_neg (by decide : ¬ ((!true) = true)),
    quotient_cells_eq, bind_some', if_neg hg, quotient_slots_eq, bind_some', quotient_mix64_eq,
    bind_some', quotient_of_eq, bind_some', remainder_of_eq, bind_some', if_neg hc]
  dsimp only [qfQuot, qfRem] at hrs' hfind' hsh hst2 hpres ⊢
  cases hh : (storage.getD s.toNat 0 &&& 2 == 0) with
  | false =>
    rw [hh] at hst2 hpres
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hst2
    subst hst2
    have hh' : (st2.getD s.toNat 0 &&& QF_CONTINUATION == 0) = false := hh
    simp only [hrs', hfind', hpres, hh', hsh, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      quotient_load_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, quotient_store_load]
    rfl
  | true =>
    rw [hh] at hst2 hpres
    have hh' : (storage.getD s.toNat 0 &&& QF_CONTINUATION == 0) = true := hh
    cases hx : (storage.getD ((s + 1) &&& (qfSlots cfg - 1)).toNat 0 &&& 2 == 0) with
    | false =>
      rw [hx] at hst2
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hst2
      subst hst2
      have hx' : (st2.getD ((s + 1) &&& (qfSlots cfg - 1)).toNat 0 &&& QF_CONTINUATION == 0) =
          false := hx
      simp only [hrs', hfind', hpres, hh', hx', hsh, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, ite_some', quotient_load_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, quotient_store_load]
      rfl
    | true =>
      rw [hx] at hst2
      simp only [Bool.and_self, ↓reduceIte] at hst2
      subst hst2
      have hx' : (storage.getD ((s + 1) &&& (qfSlots cfg - 1)).toNat 0 &&& QF_CONTINUATION == 0) =
          true := hx
      have hsh' : quotient_shift_out
          (storage.setIfInBounds (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat
            (storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&&
              (QF_OCCUPIED ^^^ 65535)))
          (qfSlots cfg - 1) s (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))) fuel = some ((), st3) := hsh
      simp only [hrs', hfind', hpres, hh', hx', hsh', Bool.and_self, Bool.false_eq_true,
        ↓reduceIte, ite_some', quotient_load_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, quotient_store_load]
      rfl

theorem fixup_true (v : UInt16) :
    fixup v true >>> 3 = v >>> 3 ∧ fixup v true &&& 1 = v &&& 1 ∧ fixup v true &&& 2 = 0 ∧
    fixup v true &&& 4 = 0 := by
  unfold fixup bne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

theorem fixup_false (v : UInt16) :
    fixup v false >>> 3 = v >>> 3 ∧ fixup v false &&& 1 = v &&& 1 ∧ fixup v false &&& 2 = 0 ∧
    fixup v false &&& 4 = v &&& 4 := by
  unfold fixup bne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

theorem fixup_rem (v : UInt16) (sq : Bool) : fixup v sq >>> 3 = v >>> 3 := by
  cases sq
  · exact (fixup_false v).1
  · exact (fixup_true v).1

theorem fixup_occ (v : UInt16) (sq : Bool) : fixup v sq &&& 1 = v &&& 1 := by
  cases sq
  · exact (fixup_false v).2.1
  · exact (fixup_true v).2.1

theorem fixup_cont (v : UInt16) (sq : Bool) : fixup v sq &&& 2 = 0 := by
  cases sq
  · exact (fixup_false v).2.2.1
  · exact (fixup_true v).2.2.1

theorem fixup_zero (sq : Bool) : fixup 0 sq = 0 := by
  cases sq <;> rfl

private theorem b_sh7 (v : UInt16) (h : v &&& 4 ≠ 0) : v &&& 7 ≠ 0 ∧ v &&& 7 ≠ 1 := by
  refine ⟨?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

private theorem b_meta1 (v : UInt16) (h1 : v &&& 1 ≠ 0) (h2 : v &&& 2 = 0) (h4 : v &&& 4 = 0) :
    v &&& 7 = 1 := by
  bv_decide (config := { timeout := 120 })

variable {cfg : Quotient} {n z : Nat} {st : Array UInt16} {m : Nat} {Q P : Nat → Nat}
  {R : Nat → UInt16}

/-- The rest of the cluster after fingerprint `kk`: the indices up to
`kend` are shifted and contiguous, and `kend` is in its canonical slot or
past the end. -/
theorem block_end (L : Layout st n z m Q P R) (kk : Nat) (hkk : kk < m) :
    ∃ kend, kk < kend ∧ kend ≤ m ∧ (∀ i, kk < i → i < kend → P i = P (i - 1) + 1 ∧ P i ≠ Q i) ∧
      (kend < m → P kend = Q kend) := by
  have h : ∀ d, kk + 1 + d ≤ m → ∃ kend, kk < kend ∧ kend ≤ kk + 1 + d ∧
      (∀ i, kk < i → i < kend → P i ≠ Q i) ∧ (kend < kk + 1 + d → P kend = Q kend) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨kk + 1, by omega, by omega, fun i h1 h2 => by omega, fun h => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨kend, h1, h2, h3, h4⟩ := ih (by omega)
      by_cases hlt : kend < kk + 1 + d
      · exact ⟨kend, h1, by omega, h3, fun _ => h4 hlt⟩
      · by_cases hp : P (kk + 1 + d) = Q (kk + 1 + d)
        · exact ⟨kend, h1, by omega, h3, fun _ => by
            rw [show kend = kk + 1 + d by omega]; exact hp⟩
        · refine ⟨kk + 1 + d + 1, by omega, by omega, fun i hi1 hi2 => ?_, fun h => by omega⟩
          by_cases hik : i < kend
          · exact h3 i hi1 hik
          · rw [show i = kk + 1 + d by omega]; exact hp
  obtain ⟨kend, h1, h2, h3, h4⟩ := h (m - kk - 1) (by omega)
  refine ⟨kend, h1, by omega, fun i hi1 hi2 => ⟨?_, h3 i hi1 hi2⟩, fun h => h4 (by omega)⟩
  have hne := h3 i hi1 hi2
  by_cases hq : Q i ≤ P (i - 1)
  · have := L.pstep_hi (i - 1) (by omega) (by rw [show i - 1 + 1 = i by omega]; exact hq)
    rwa [show i - 1 + 1 = i by omega] at this
  · have := L.pstep_lo (i - 1) (by omega) (by rw [show i - 1 + 1 = i by omega]; omega)
    rw [show i - 1 + 1 = i by omega] at this
    exact absurd this hne

/-- **The table `quotient_remove` leaves is the layout with the fingerprint
deleted.** `k … er` is the run of offset `j`, `kk` the removed index, `kend`
the end of its cluster tail; `st2` is the table after the occupied bit of
`j` is cleared (when the run had one entry), `st3` the table after
`quotient_shift_out`, and `st'` the table after the fix-up of a removed run
head. -/
theorem remove_table {st2 st3 st' : Array UInt16} (L : Layout st n z (m + 1) Q P R)
    (j k er kk kend : Nat) (hke : k ≤ er) (her : er < m + 1)
    (hlo : ∀ i, i < k → Q i < j) (hrun : ∀ i, k ≤ i → i ≤ er → Q i = j)
    (hhi : ∀ i, er < i → i < m + 1 → j < Q i) (hk1 : k ≤ kk) (hk2 : kk ≤ er)
    (hkend1 : kk < kend) (hkend2 : kend ≤ m + 1)
    (hblock : ∀ i, kk < i → i < kend → P i = P (i - 1) + 1 ∧ P i ≠ Q i)
    (hstopk : kend < m + 1 → P kend = Q kend)
    (h2 : ∀ o, o < n → o ≠ j → cell st2 n z o = cell st n z o)
    (h2j : cell st2 n z j =
      if kk = k ∧ kk = er then cell st n z j &&& (1 ^^^ 65535) else cell st n z j)
    (h3mid : ∀ i, kk < i → i < kend → cell st3 n z (P (i - 1)) =
      mv (cell st2 n z (P i)) (cell st2 n z (P (i - 1))) (decide (Q i = P (i - 1))))
    (h3end : cell st3 n z (P (kend - 1)) = 0)
    (h3out : ∀ o, o < n → (o < P kk ∨ P (kend - 1) < o) → cell st3 n z o = cell st2 n z o)
    (h4 : ∀ o, o < n → o ≠ P kk → cell st' n z o = cell st3 n z o)
    (h4s : cell st' n z (P kk) =
      if kk = k then fixup (cell st3 n z (P kk)) (decide (P kk = j)) else cell st3 n z (P kk)) :
    Layout st' n z m (del Q kk) (delP P kend) (del R kk) := by
  have hqk : Q kk = j := hrun kk hk1 hk2
  have hqp := L.q_le_p
  have hpl := L.plt
  have hpmono : ∀ i i', i < i' → i' < m + 1 → P i < P i' := L.p_lt
  have hQm : ∀ i i', i ≤ i' → i' < m + 1 → Q i ≤ Q i' := L.q_le
  have hjle : j ≤ P kk := by have := hqp kk (by omega); omega
  have hjn : j < n := by have := hpl kk (by omega); omega
  have hple : P kk ≤ P (kend - 1) := L.p_le kk (kend - 1) (by omega) (by omega)
  have hkey : P kk = j → kk = k := by
    intro h
    apply Classical.byContradiction; intro hne
    have a := hpmono k kk (by omega) (by omega)
    have b := hqp k (by omega)
    have c := hrun k (Nat.le_refl _) hke
    omega
  have hout' : ∀ o, o < n → (o < P kk ∨ P (kend - 1) < o) → cell st' n z o = cell st2 n z o := by
    intro o ho hrg
    rw [h4 o ho (by omega), h3out o ho hrg]
  have h2bits : ∀ o, o < n → cell st2 n z o >>> 3 = cell st n z o >>> 3 ∧
      cell st2 n z o &&& 2 = cell st n z o &&& 2 ∧ cell st2 n z o &&& 4 = cell st n z o &&& 4 := by
    intro o ho
    by_cases hoj : o = j
    · rw [hoj, h2j]
      by_cases hs : kk = k ∧ kk = er
      · rw [if_pos hs]
        obtain ⟨a, -, c, d⟩ := bv_free (cell st n z j)
        exact ⟨a, c, d⟩
      · rw [if_neg hs]; exact ⟨rfl, rfl, rfl⟩
    · rw [h2 o ho hoj]; exact ⟨rfl, rfl, rfl⟩
  have h2occ : ∀ o, o < n →
      (cell st2 n z o &&& 1 ≠ 0 ↔ ∃ i, i < m + 1 ∧ i ≠ kk ∧ Q i = o) := by
    intro o ho
    by_cases hoj : o = j
    · rw [hoj, h2j]
      by_cases hs : kk = k ∧ kk = er
      · rw [if_pos hs, (bv_free (cell st n z j)).2.1]
        constructor
        · intro h; exact absurd rfl h
        · rintro ⟨i, hi, hne, hq⟩
          exfalso
          by_cases h1 : i < k
          · have := hlo i h1; omega
          · by_cases h2' : er < i
            · have := hhi i h2' hi; omega
            · omega
      · rw [if_neg hs, L.occ j hjn]
        constructor
        · intro _
          by_cases hkk' : kk = k
          · exact ⟨er, her, by omega, hrun er hke (Nat.le_refl _)⟩
          · exact ⟨k, by omega, by omega, hrun k (Nat.le_refl _) hke⟩
        · rintro ⟨i, hi, _, hq⟩; exact ⟨i, hi, hq⟩
    · rw [h2 o ho hoj, L.occ o ho]
      constructor
      · rintro ⟨i, hi, hq⟩
        exact ⟨i, hi, fun h => hoj (by rw [← hq, h, hqk]), hq⟩
      · rintro ⟨i, hi, _, hq⟩; exact ⟨i, hi, hq⟩
  have hpk : ∀ i, kk < i → i < kend → ∃ v,
      cell st' n z (P (i - 1)) =
        (if i = kk + 1 ∧ kk = k then fixup v (decide (P kk = j)) else v) ∧
      v >>> 3 = cell st n z (P i) >>> 3 ∧ v &&& 2 = cell st n z (P i) &&& 2 ∧
      v &&& 1 = cell st2 n z (P (i - 1)) &&& 1 ∧
      (v &&& 4 ≠ 0 ↔ ¬ (cell st2 n z (P (i - 1)) &&& 1 ≠ 0 ∧ cell st n z (P i) &&& 2 = 0 ∧
        Q i = P (i - 1))) := by
    intro i hi1 hi2
    have hne := hblock i hi1 hi2
    have hPi : P kk < P i := hpmono kk i hi1 (by omega)
    have hc2 : cell st2 n z (P i) = cell st n z (P i) := h2 _ (hpl i (by omega)) (by omega)
    obtain ⟨f1, f2, f3, f4⟩ :=
      mv_facts (cell st2 n z (P i)) (cell st2 n z (P (i - 1))) (decide (Q i = P (i - 1)))
    refine ⟨mv (cell st2 n z (P i)) (cell st2 n z (P (i - 1))) (decide (Q i = P (i - 1))), ?_,
      by rw [f1, hc2], by rw [f3, hc2], f2, ?_⟩
    · by_cases hik : i = kk + 1
      · have e : i - 1 = kk := by omega
        have h3 := h3mid i hi1 hi2
        rw [e] at h3 ⊢
        rw [h4s, h3]
        by_cases hk : kk = k
        · rw [if_pos hk, if_pos ⟨hik, hk⟩]
        · rw [if_neg hk, if_neg (fun h => hk h.2)]
      · have hne' : P (i - 1) ≠ P kk := by
          have := hpmono kk (i - 1) (by omega) (by omega); omega
        rw [h4 _ (hpl (i - 1) (by omega)) hne', h3mid i hi1 hi2, if_neg (fun h => hik h.1)]
    · rw [f4, hc2]
      have hsh := (L.shifted i (by omega)).mpr hne.2
      constructor
      · rintro ⟨_, hnot⟩ ⟨a, b, c⟩; exact hnot ⟨a, b, decide_eq_true c⟩
      · intro hnot; exact ⟨hsh, fun ⟨a, b, c⟩ => hnot ⟨a, b, of_decide_eq_true c⟩⟩
  apply layout_delete L kk kend hkend1 hkend2 hblock hstopk
  · intro o ho hrg; rw [hout' o ho hrg]; exact (h2bits o ho).1
  · intro o ho hrg; rw [hout' o ho hrg]; exact (h2bits o ho).2.1
  · intro o ho hrg; rw [hout' o ho hrg]; exact (h2bits o ho).2.2
  · by_cases hd : kend - 1 = kk
    · rw [hd] at h3end ⊢
      rw [h4s, h3end]
      by_cases hk : kk = k
      · rw [if_pos hk]; exact fixup_zero _
      · rw [if_neg hk]
    · have := hpmono kk (kend - 1) (by omega) (by omega)
      rw [h4 _ (hpl (kend - 1) (by omega)) (by omega)]; exact h3end
  · intro o ho hoe
    have hocc' : cell st' n z o &&& 1 = cell st2 n z o &&& 1 := by
      by_cases hrg : o < P kk ∨ P (kend - 1) < o
      · rw [hout' o ho hrg]
      · have hblockP := contig_add P kk (kend - 1) (fun i h1 h2 => (hblock i h1 (by omega)).1)
        have he := hblockP (kend - 1 - kk) (by omega)
        rw [show kk + (kend - 1 - kk) = kend - 1 by omega] at he
        have hi := hblockP (o - P kk + 1) (by omega)
        obtain ⟨v, hc, -, -, hv1, -⟩ := hpk (kk + (o - P kk + 1)) (by omega) (by omega)
        rw [show kk + (o - P kk + 1) - 1 = kk + (o - P kk) by omega] at hc hv1
        have ho' : P (kk + (o - P kk)) = o := by
          have := hblockP (o - P kk) (by omega); omega
        rw [ho'] at hc hv1
        rw [hc, ← hv1]
        split
        · exact fixup_occ _ _
        · rfl
    rw [hocc', h2occ o ho]
  · intro i hi1 hi2
    obtain ⟨v, hc, hr, -, -, -⟩ := hpk i hi1 hi2
    rw [hc, ← hr]
    split
    · exact fixup_rem _ _
    · rfl
  · intro i hi1 hi2
    obtain ⟨v, hc, -, h2c, -, -⟩ := hpk i hi1 hi2
    rw [hc]
    by_cases hf : i = kk + 1 ∧ kk = k
    · rw [if_pos hf, fixup_cont]
      constructor
      · intro h; exact absurd rfl h
      · rintro ⟨_, h⟩
        exfalso
        obtain ⟨h0, hq⟩ := h hf.1
        have := hlo (kk - 1) (by omega)
        omega
    · rw [if_neg hf, h2c]
      constructor
      · intro h
        refine ⟨h, fun hik => ?_⟩
        have hk' : k < kk := by
          apply Classical.byContradiction; intro hx; exact hf ⟨hik, by omega⟩
        exact ⟨by omega, by rw [hqk, hrun (kk - 1) (by omega) (by omega)]⟩
      · rintro ⟨h, _⟩; exact h
  · intro i hi1 hi2
    obtain ⟨v, hc, -, -, -, h4c⟩ := hpk i hi1 hi2
    have hne := hblock i hi1 hi2
    have hoccf : Q i = P (i - 1) → cell st2 n z (P (i - 1)) &&& 1 ≠ 0 := fun hq =>
      (h2occ (P (i - 1)) (hpl (i - 1) (by omega))).mpr ⟨i, by omega, by omega, hq⟩
    have hnc : (P kk ≠ j ∨ ¬ (i = kk + 1 ∧ kk = k)) → P (i - 1) = Q i →
        cell st n z (P i) &&& 2 = 0 := by
      intro hx heq
      apply Classical.byContradiction; intro hcne
      have hq := ((L.cont i (by omega)).mp hcne).2
      by_cases hik : i = kk + 1
      · have e : i - 1 = kk := by omega
        rw [e] at heq hq
        have hpj : P kk = j := by omega
        rcases hx with hx | hx
        · exact hx hpj
        · exact hx ⟨hik, hkey hpj⟩
      · have := (hblock (i - 1) (by omega) (by omega)).2
        omega
    by_cases hf : i = kk + 1 ∧ kk = k
    · rw [hc, if_pos hf]
      have e : i - 1 = kk := by omega
      by_cases hsj : P kk = j
      · rw [decide_eq_true hsj, (fixup_true v).2.2.2, e]
        have a := hqp i (by omega)
        have b := hQm kk i (by omega) (by omega)
        rw [e] at hne
        constructor
        · intro h; exact absurd rfl h
        · intro h; exfalso; omega
      · rw [decide_eq_false hsj, (fixup_false v).2.2.2, h4c]
        constructor
        · intro hnot heq
          exact hnot ⟨hoccf heq.symm, hnc (Or.inl hsj) heq, heq.symm⟩
        · intro hne' ⟨_, _, heq⟩; exact hne' heq.symm
    · rw [hc, if_neg hf, h4c]
      constructor
      · intro hnot heq
        exact hnot ⟨hoccf heq.symm, hnc (Or.inr hf) heq, heq.symm⟩
      · intro hne' ⟨_, _, heq⟩; exact hne' heq.symm

private theorem getD_set_ne' (a : Array UInt16) (i k : Nat) (v : UInt16) (h : i ≠ k) :
    (a.setIfInBounds i v).getD k 0 = a.getD k 0 := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- **`quotient_remove` in one frame.** Read from an empty slot `z`, on a
layout of `m + 1` fingerprints one of which has the key's quotient offset
`j` and remainder, `quotient_remove` returns `.Ok true` and a storage that
is the layout with one such fingerprint (index `kk`) deleted, with the
count cells holding `m`. -/
theorem remove_frame (F : Frame cfg n z) (L : Layout st n z (m + 1) Q P R) (hash : UInt64)
    (fuel : Nat) (had : qfAdequate st cfg) (hcount : (qfCount st cfg).toNat = m + 1)
    (j : Nat) (hjn : j < n) (hjq : slotU n z j = qfQuot cfg hash)
    (hpres : ∃ i, i < m + 1 ∧ Q i = j ∧ R i = qfRem cfg hash) (hf : 2 * n + 2 ≤ fuel) :
    ∃ st' kk kend, quotient_remove st cfg hash fuel = some (.Ok true, st') ∧
      st'.size = st.size ∧ kk < m + 1 ∧ Q kk = j ∧ R kk = qfRem cfg hash ∧
      Layout st' n z m (del Q kk) (delP P kend) (del R kk) ∧ (qfCount st' cfg).toNat = m := by
  have hv := F.hv
  have hn := F.hn
  obtain ⟨hsz', hs1, -⟩ := qf_layout st cfg hv had
  have hsz : n + 2 ≤ st.size := by rw [hn]; exact hsz'
  have hn0 := F.two_le
  have hqp := L.q_le_p
  have hpl := L.plt
  have hpmono : ∀ i i', i < i' → i' < m + 1 → P i < P i' := L.p_lt
  have hQm : ∀ i i', i ≤ i' → i' < m + 1 → Q i ≤ Q i' := L.q_le
  have hmn := L.m_lt (by omega)
  obtain ⟨k, er, hke, her, hlo, hrun, hhi⟩ :=
    L.run_of j (by obtain ⟨i, hi, hq, -⟩ := hpres; exact ⟨i, hi, hq⟩)
  have hqk := hrun k (Nat.le_refl _) hke
  have hstart := run_start_spec F L j k (by omega) hlo hqk
    (fun i h1 h2 => by
      by_cases hie : i ≤ er
      · have := hrun i h1 hie; omega
      · have := hhi i (by omega) h2; omega) fuel hf
  have hend : er + 1 < m + 1 → Q (er + 1) ≠ Q er := fun h => by
    have := hhi (er + 1) (by omega) h; have := hrun er hke (Nat.le_refl _); omega
  obtain ⟨o, hfind, hres⟩ := find_spec F L (qfRem cfg hash) k er her
    (fun i h1 h2 => by rw [hrun i h1 h2, hqk]) hend
    (er - k + 1) k fuel (by omega) (Nat.le_refl _) hke (by omega) (fun t h1 h2 => by omega)
  obtain ⟨kk, hk1, hk2, hokk, hrk⟩ :
      ∃ kk, k ≤ kk ∧ kk ≤ er ∧ o = P kk ∧ R kk = qfRem cfg hash := by
    obtain ⟨i, hi, hqi, hri⟩ := hpres
    have hik : k ≤ i := by
      apply Classical.byContradiction; intro h; have := hlo i (by omega); omega
    have hie : i ≤ er := by
      apply Classical.byContradiction; intro h; have := hhi i (by omega) hi; omega
    rcases hres with ⟨i', h1, h2, h3, h4, h5⟩ | ⟨-, h5⟩
    · refine ⟨i', h1, h2, h3, ?_⟩
      have hle : i' ≤ i := by
        apply Classical.byContradiction; intro hlt
        have := h5 i hik (by omega)
        rw [hri] at this; exact UInt16.lt_irrefl _ this
      have := L.r_add (i - i') i' (by omega)
        (by rw [show i' + (i - i') = i by omega, hqi, hrun i' h1 h2])
      rw [show i' + (i - i') = i by omega, hri] at this
      exact UInt16.le_antisymm this h4
    · exfalso
      have := h5 i hik hie
      rw [hri] at this; exact UInt16.lt_irrefl _ this
  subst hokk
  have hfv : quotient_find_view st (qfSlots cfg - 1) (slotU n z (P k)) (qfRem cfg hash) fuel =
      some (slotU n z (P kk)) := by
    unfold quotient_find_view
    simp only [hfind, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  have hqkk : Q kk = j := hrun kk hk1 hk2
  have hj1 : 1 ≤ j := by have := L.qpos k (by omega); omega
  have hjle : j ≤ P kk := by have := hqp kk (by omega); omega
  have hkrem : cell st n z (P kk) >>> 3 = qfRem cfg hash := by rw [L.rem kk (by omega), hrk]
  have hkcont : cell st n z (P kk) &&& 2 ≠ 0 ↔ kk ≠ k := by
    rw [L.cont kk (by omega)]
    constructor
    · rintro ⟨h0, hq⟩ hkk
      have := hlo (kk - 1) (by omega); omega
    · intro hkk
      exact ⟨by omega, by rw [hqkk, hrun (kk - 1) (by omega) (by omega)]⟩
  have hnext : cell st n z (P kk + 1) &&& 2 ≠ 0 ↔ kk < er := by
    constructor
    · intro h
      apply Classical.byContradiction; intro hno
      have hkk : kk = er := by omega
      rw [hkk] at h
      exact h (L.after_clear er her hend)
    · intro h
      have hq : Q (kk + 1) = j := hrun (kk + 1) (by omega) (by omega)
      have hp := L.pstep_hi kk (by omega) (by omega)
      rw [← hp]
      exact (L.cont (kk + 1) (by omega)).mpr ⟨by omega, by rw [Nat.add_sub_cancel, hq, hqkk]⟩
  have hhead : (cell st n z (P kk) &&& 2 == 0) = decide (kk = k) := by
    by_cases hkk : kk = k
    · rw [decide_eq_true hkk]
      apply beq_iff_eq.mpr
      apply Classical.byContradiction; intro h; exact (hkcont.mp h) hkk
    · rw [decide_eq_false hkk]; exact beq_eq_false_iff_ne.mpr (hkcont.mpr hkk)
  have hnx : (cell st n z (P kk + 1) &&& 2 == 0) = decide (kk = er) := by
    by_cases hkk : kk = er
    · rw [decide_eq_true hkk]
      apply beq_iff_eq.mpr
      apply Classical.byContradiction; intro h; have := hnext.mp h; omega
    · rw [decide_eq_false hkk]; exact beq_eq_false_iff_ne.mpr (hnext.mpr (by omega))
  have hpresb : ((st.getD (slotU n z (P kk)).toNat 0 >>> 3 != qfRem cfg hash) ||
      ((slotU n z (P kk) != slotU n z (P k)) &&
        (st.getD (slotU n z (P kk)).toNat 0 &&& 2 == 0))) = false := by
    rw [cell_slot F, hkrem, bne_self_eq_false, Bool.false_or, hhead]
    by_cases hkk : kk = k
    · rw [hkk, bne_self_eq_false, Bool.false_and]
    · rw [decide_eq_false hkk, Bool.and_false]
  obtain ⟨st2, hst2⟩ : ∃ st2, st2 = if ((st.getD (slotU n z (P kk)).toNat 0 &&& 2 == 0) &&
      (st.getD ((slotU n z (P kk) + 1) &&& (qfSlots cfg - 1)).toNat 0 &&& 2 == 0)) = true then
      st.setIfInBounds (qfQuot cfg hash).toNat
        (st.getD (qfQuot cfg hash).toNat 0 &&& (1 ^^^ 65535))
    else st := ⟨_, rfl⟩
  have hst2' : st2 = if kk = k ∧ kk = er then
      st.setIfInBounds (slotU n z j).toNat (cell st n z j &&& (1 ^^^ 65535)) else st := by
    rw [hst2, slot_next F, cell_slot F, cell_slot F, hhead, hnx, ← hjq, cell_slot F]
    by_cases hs : kk = k ∧ kk = er
    · rw [if_pos hs, decide_eq_true hs.1, decide_eq_true hs.2]; rfl
    · rw [if_neg hs]
      by_cases hkk : kk = k
      · rw [decide_eq_true hkk, decide_eq_false (fun h => hs ⟨hkk, h⟩)]; rfl
      · rw [decide_eq_false hkk]; rfl
  have hsz2 : st2.size = st.size := by
    rw [hst2']; split
    · rw [Array.size_setIfInBounds]
    · rfl
  have h2 : ∀ o, o ≤ n → o ≠ j → cell st2 n z o = cell st n z o := by
    intro o ho hoj
    rw [hst2']; split
    · by_cases hon : o = n
      · rw [hon, cell_wrap, cell_wrap]
        exact cell_set_ne F st j 0 _ hjn (by omega) (by omega)
      · exact cell_set_ne F st j o _ hjn (by omega) (fun h => hoj h.symm)
    · rfl
  have h2j : cell st2 n z j =
      if kk = k ∧ kk = er then cell st n z j &&& (1 ^^^ 65535) else cell st n z j := by
    rw [hst2']
    by_cases hs : kk = k ∧ kk = er
    · rw [if_pos hs, if_pos hs]; exact cell_set_eq F st j _ (by omega)
    · rw [if_neg hs, if_neg hs]
  have h2tail : ∀ i, n ≤ i → st2.getD i 0 = st.getD i 0 := by
    intro i hi
    rw [hst2']; split
    · exact tail_set F st j _ i hi
    · rfl
  obtain ⟨kend, hkend1, hkend2, hblock, hstopk⟩ := block_end L kk (by omega)
  have hblockP := contig_add P kk (kend - 1) (fun i h1 h2 => (hblock i h1 (by omega)).1)
  have he : P (kend - 1) = P kk + (kend - 1 - kk) := by
    have := hblockP (kend - 1 - kk) (by omega)
    rwa [show kk + (kend - 1 - kk) = kend - 1 by omega] at this
  have hen := hpl (kend - 1) (by omega)
  have hcellb : ∀ t, t < kend - 1 - kk →
      cell st2 n z (P kk + t + 1) = cell st n z (P (kk + (t + 1))) := by
    intro t ht
    have hp := hblockP (t + 1) (by omega)
    rw [h2 _ (by omega) (by omega), hp, Nat.add_assoc]
  have hcont : ∀ t, t < kend - 1 - kk →
      cell st2 n z (P kk + t + 1) &&& 7 ≠ 0 ∧ cell st2 n z (P kk + t + 1) &&& 7 ≠ 1 := by
    intro t ht
    rw [hcellb t ht]
    exact b_sh7 _ ((L.shifted (kk + (t + 1)) (by omega)).mpr (hblock _ (by omega) (by omega)).2)
  have hstop : cell st2 n z (P kk + (kend - 1 - kk) + 1) &&& 7 = 0 ∨
      cell st2 n z (P kk + (kend - 1 - kk) + 1) &&& 7 = 1 := by
    rw [h2 _ (by omega) (by omega), ← he]
    by_cases hx : kend < m + 1 ∧ P kend = P (kend - 1) + 1
    · right
      rw [← hx.2]
      have hpq := hstopk hx.1
      apply b_meta1
      · exact (L.occ (P kend) (hpl kend hx.1)).mpr ⟨kend, hx.1, hpq.symm⟩
      · apply Classical.byContradiction; intro hc
        have hq := ((L.cont kend hx.1).mp hc).2
        have := hqp (kend - 1) (by omega)
        omega
      · apply Classical.byContradiction; intro hc
        exact (L.shifted kend hx.1).mp hc hpq
    · left
      have hz : cell st n z (P (kend - 1) + 1) = 0 := by
        by_cases hnn : P (kend - 1) + 1 = n
        · rw [hnn, cell_wrap]; exact L.zero
        · apply L.unused _ (by omega)
          intro i hi heq
          by_cases hik : i < kend
          · have := L.p_le i (kend - 1) (by omega) (by omega); omega
          · have a := L.p_le kend i (by omega) hi
            have b := hpmono (kend - 1) kend (by omega) (by omega)
            have c : P kend ≠ P (kend - 1) + 1 := fun h => hx ⟨by omega, h⟩
            omega
      rw [hz]; rfl
  have hownc : ∀ t, t < kend - 1 - kk → cell st2 n z (P kk + t + 1) &&& 2 ≠ 0 →
      Q (kk + (t + 1)) = Q (kk + t) := by
    intro t ht hc
    rw [hcellb t ht] at hc
    have := ((L.cont (kk + (t + 1)) (by omega)).mp hc).2
    rwa [show kk + (t + 1) - 1 = kk + t by omega] at this
  have hownh : ∀ t, t < kend - 1 - kk → cell st2 n z (P kk + t + 1) &&& 2 = 0 →
      Q (kk + t) < Q (kk + (t + 1)) ∧ Q (kk + (t + 1)) < n ∧
        cell st2 n z (Q (kk + (t + 1))) &&& 1 ≠ 0 ∧
        ∀ x, Q (kk + t) < x → x < Q (kk + (t + 1)) → cell st2 n z x &&& 1 = 0 := by
    intro t ht hc
    rw [hcellb t ht] at hc
    have hge := hQm kk (kk + t) (by omega) (by omega)
    have hmono := L.qmono (kk + t) (by omega)
    have hne : Q (kk + (t + 1)) ≠ Q (kk + t) := fun h =>
      (L.cont (kk + (t + 1)) (by omega)).mpr ⟨by omega, by
        rw [show kk + (t + 1) - 1 = kk + t by omega]; exact h⟩ hc
    have hqn : Q (kk + (t + 1)) < n := by
      have := hqp (kk + (t + 1)) (by omega); have := hpl (kk + (t + 1)) (by omega); omega
    rw [show kk + t + 1 = kk + (t + 1) by omega] at hmono
    refine ⟨by omega, hqn, ?_, fun x hx1 hx2 => ?_⟩
    · rw [h2 _ (by omega) (by omega)]
      exact (L.occ _ hqn).mpr ⟨kk + (t + 1), by omega, rfl⟩
    · rw [h2 x (by omega) (by omega)]
      apply Classical.byContradiction; intro hoc
      obtain ⟨i, hi, hq⟩ := (L.occ x (by omega)).mp hoc
      by_cases hik : i ≤ kk + t
      · have := hQm i (kk + t) hik (by omega); omega
      · have := hQm (kk + (t + 1)) i (by omega) hi; omega
  obtain ⟨st3, hsh, hsz3, hmid, hend3, hout3, htail3⟩ :=
    shift_out_spec F (kend - 1 - kk) (fun t => Q (kk + t)) st2 (P kk) fuel (by omega) (by omega)
      (by omega) (by omega) hcont hstop hownc hownh
  have hsh' : quotient_shift_out st2 (qfSlots cfg - 1) (slotU n z (P kk)) (qfQuot cfg hash) fuel =
      some ((), st3) := by
    rw [← hjq, ← hqkk]; exact hsh
  have hoccj : st.getD (qfQuot cfg hash).toNat 0 &&& 1 ≠ 0 := by
    rw [← hjq, cell_slot F]; exact (L.occ j hjn).mpr ⟨k, by omega, hqk⟩
  have hstart' : quotient_run_start_view st (qfSlots cfg - 1) (qfQuot cfg hash) fuel =
      some (slotU n z (P k)) := by
    rw [← hjq]; exact hstart
  have hcode := remove_code st cfg hash fuel hv had hoccj (slotU n z (P k)) (slotU n z (P kk))
    st2 st3 hstart' hfv hpresb hst2 hsh'
  obtain ⟨st4, hst4⟩ : ∃ st4, st4 = if kk = k then
      st3.setIfInBounds (slotU n z (P kk)).toNat
        (fixup (cell st3 n z (P kk)) (decide (P kk = j)))
    else st3 := ⟨_, rfl⟩
  have hsq : (slotU n z (P kk) == qfQuot cfg hash) = decide (P kk = j) := by
    rw [← hjq]
    by_cases h : P kk = j
    · rw [h, beq_self_eq_true, decide_eq_true rfl]
    · rw [beq_eq_false_iff_ne.mpr (fun hh => h (slot_inj F _ _ (hpl kk (by omega)) hjn hh)),
        decide_eq_false h]
  obtain ⟨out, hout_def⟩ : ∃ out, out = remOut st3 cfg (slotU n z (P kk)) (qfQuot cfg hash)
      (st.getD (slotU n z (P kk)).toNat 0 &&& 2 == 0) := ⟨_, rfl⟩
  have hout : out = (st4.setIfInBounds (qfSlots cfg).toNat
      (((qfCount st4 cfg - 1) &&& 65535).toUInt16)).setIfInBounds
        (qfSlots cfg + 1).toNat (((qfCount st4 cfg - 1) >>> 16).toUInt16) := by
    have e : (if (st.getD (slotU n z (P kk)).toNat 0 &&& 2 == 0) = true then
        st3.setIfInBounds (slotU n z (P kk)).toNat
          (fixup (st3.getD (slotU n z (P kk)).toNat 0) (slotU n z (P kk) == qfQuot cfg hash))
        else st3) = st4 := by
      rw [hst4, cell_slot F, cell_slot F, hhead, hsq]
      by_cases hkk : kk = k
      · rw [if_pos hkk, decide_eq_true hkk]; rfl
      · rw [if_neg hkk, decide_eq_false hkk]; rfl
    rw [hout_def]
    unfold remOut
    rw [e]
  have hsz4 : st4.size = st.size := by
    rw [hst4]; split
    · rw [Array.size_setIfInBounds]; omega
    · omega
  have hc4 : ∀ o, o < n → o ≠ P kk → cell st4 n z o = cell st3 n z o := by
    intro o ho hne
    rw [hst4]; split
    · exact cell_set_ne F st3 (P kk) o _ (hpl kk (by omega)) ho (fun h => hne h.symm)
    · rfl
  have hc4s : cell st4 n z (P kk) =
      if kk = k then fixup (cell st3 n z (P kk)) (decide (P kk = j))
      else cell st3 n z (P kk) := by
    rw [hst4]
    by_cases hkk : kk = k
    · rw [if_pos hkk, if_pos hkk]; exact cell_set_eq F st3 (P kk) _ (by omega)
    · rw [if_neg hkk, if_neg hkk]
  have h4tail : ∀ i, n ≤ i → st4.getD i 0 = st.getD i 0 := by
    intro i hi
    rw [← h2tail i hi, ← htail3 i hi, hst4]; split
    · exact tail_set F st3 (P kk) _ i hi
    · rfl
  have hcnt4 : qfCount st4 cfg = qfCount st cfg := by
    unfold qfCount
    rw [h4tail _ (by omega), h4tail _ (by omega)]
  have hcout : ∀ o, cell out n z o = cell st4 n z o := by
    intro o
    have hlt : (z + o) % n < n := Nat.mod_lt _ (by omega)
    rw [hout]
    unfold cell
    rw [getD_set_ne' _ _ _ _ (by omega), getD_set_ne' _ _ _ _ (by omega)]
  have hcnt : (qfCount out cfg).toNat = m := by
    rw [hout, count_store st4 cfg _ hv (by rw [hsz4, ← hn]; exact hsz), hcnt4]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
    omega
  refine ⟨out, kk, kend, by rw [hout_def]; exact hcode, ?_, by omega, hqkk, hrk, ?_, hcnt⟩
  · rw [hout, Array.size_setIfInBounds, Array.size_setIfInBounds, hsz4]
  apply remove_table L j k er kk kend hke her hlo hrun hhi hk1 hk2 hkend1 hkend2 hblock hstopk
    (st2 := st2) (st3 := st3)
  · exact fun o ho hoj => h2 o (by omega) hoj
  · exact h2j
  · intro i hi1 hi2
    have hp1 := hblockP (i - 1 - kk) (by omega)
    rw [show kk + (i - 1 - kk) = i - 1 by omega] at hp1
    have hp2 := hblockP (i - 1 - kk + 1) (by omega)
    rw [show kk + (i - 1 - kk + 1) = i by omega] at hp2
    have hm : cell st3 n z (P kk + (i - 1 - kk)) =
        mv (cell st2 n z (P kk + (i - 1 - kk) + 1)) (cell st2 n z (P kk + (i - 1 - kk)))
          (decide (Q (kk + (i - 1 - kk + 1)) = P kk + (i - 1 - kk))) := hmid (i - 1 - kk) (by omega)
    rw [show kk + (i - 1 - kk + 1) = i by omega] at hm
    rw [hp1, hp2]
    exact hm
  · rw [he]; exact hend3
  · intro o ho hrg
    exact hout3 o ho (by
      rcases hrg with h | h
      · exact Or.inl h
      · exact Or.inr (by omega))
  · intro o ho hne
    rw [hcout, hc4 o ho hne]
  · rw [hcout, hc4s]

/-- `quotient_remove` on an occupied quotient whose lookup does not find the
fingerprint: `.NotPresent`, storage unchanged. -/
theorem remove_code_absent (storage : Array UInt16) (cfg : Quotient) (hash : UInt64) (fuel : Nat)
    (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hocc : storage.getD (qfQuot cfg hash).toNat 0 &&& 1 ≠ 0) (start s : UInt32)
    (hrs : quotient_run_start_view storage (qfSlots cfg - 1) (qfQuot cfg hash) fuel = some start)
    (hfind : quotient_find_view storage (qfSlots cfg - 1) start (qfRem cfg hash) fuel = some s)
    (habs : ((storage.getD s.toNat 0 >>> 3 == qfRem cfg hash) &&
      ((s == start) || (storage.getD s.toNat 0 &&& QF_CONTINUATION != 0))) = false) :
    quotient_remove storage cfg hash fuel = some (.Err .NotPresent, storage) := by
  have key : ∀ (a b c : Bool), (a && (b || !c)) = false → ((!a) || ((!b) && c)) = true := by
    decide
  have hcond : ((storage.getD s.toNat 0 >>> 3 != qfRemOf cfg (qfMix (hash ^^^ cfg.seed))) ||
      ((s != start) && (storage.getD s.toNat 0 &&& QF_CONTINUATION == 0))) = true :=
    key _ _ _ habs
  have hg : ¬ (decide (storage.size.toUInt32 < qfSlots cfg + 2) = true) := by
    rw [decide_eq_true_eq]; exact had
  have hc : ¬ ((storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&& QF_OCCUPIED
      == 0) = true) := by
    rw [beq_iff_eq]; exact hocc
  have hrs' := run_start_eq _ _ _ _ _ hrs
  have hfind' := find_eq _ _ _ _ _ _ hfind
  unfold quotient_remove
  dsimp only
  rw [quotient_valid_true cfg fuel hv, bind_some', if_neg (by decide : ¬ ((!true) = true)),
    quotient_cells_eq, bind_some', if_neg hg, quotient_slots_eq, bind_some', quotient_mix64_eq,
    bind_some', quotient_of_eq, bind_some', remainder_of_eq, bind_some', if_neg hc]
  dsimp only [qfQuot, qfRem] at hrs' hfind' ⊢
  simp only [hrs', hfind', hcond, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]

end Remove

/-! ## The theorems -/

section Main

private theorem delta_eq' (q q' : UInt32) (r r' : UInt16) (x : Nat) (hx : x = q.toNat) :
    (if decide (x = q'.toNat ∧ r = r') then 1 else 0) =
      (if q' = q ∧ r' = r then (1 : Nat) else 0) := by
  by_cases h : q' = q ∧ r' = r
  · rw [if_pos h, if_pos (decide_eq_true ⟨by rw [hx, h.1], h.2.symm⟩)]
  · rw [if_neg h, if_neg]
    intro hd
    obtain ⟨a, b⟩ := of_decide_eq_true hd
    exact h ⟨UInt32.toNat_inj.mp (a.symm.trans hx), b.symm⟩

/-- **Remove preserves the invariant and removes one copy.** On a state
representing the multiset `M` of `total` fingerprints in which the key's
fingerprint is present, with a valid configuration, adequate storage and
fuel at least `2 * slots + 2`, `quotient_remove` returns `.Ok true` and the
new storage represents `M` minus one copy of the key's fingerprint. -/
theorem quotient_remove_present (storage : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hpos : 0 < M (qfQuot cfg hash) (qfRem cfg hash)) :
    ∃ st', quotient_remove storage cfg hash fuel = some (.Ok true, st') ∧ qfAdequate st' cfg ∧
      QfRep st' cfg (total - 1)
        (fun q r => M q r - if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) := by
  obtain ⟨hcount, ⟨z, hz, hz0⟩, hall⟩ := hrep
  obtain ⟨Q, P, R, L, hM⟩ := hall z hz hz0
  have F : Frame cfg (qfSlots cfg).toNat z := ⟨hv, rfl, hz⟩
  obtain ⟨j, hj, hjq, hjn⟩ := slot_of F (qfQuot cfg hash) (qfQuot_lt cfg hash hv)
  have hiff := mult_pos F L (qfQuot cfg hash) (qfRem cfg hash) j hj hjn
  have hex := hiff.mp (by rw [← hM]; exact hpos)
  obtain ⟨m, rfl⟩ : ∃ m, total = m + 1 :=
    ⟨total - 1, by obtain ⟨i, hi, -⟩ := hex; omega⟩
  obtain ⟨st', kk, kend, hrem, hsize, hkk, hqkk, hrkk, L', hcnt⟩ :=
    remove_frame F L hash fuel had hcount j hj hjq hex hf
  refine ⟨st', hrem, by unfold qfAdequate at had ⊢; rw [hsize]; exact had, ?_⟩
  rw [Nat.add_sub_cancel]
  apply qfRep_of_frame st' cfg m _ hcnt z hz _ _ _ L'
  intro q r
  show M q r - (if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) = _
  rw [hM q r, mult_del _ z m Q R kk (by omega) q r, hqkk, hrkk,
    delta_eq' (qfQuot cfg hash) q (qfRem cfg hash) r _ hjn, Nat.add_sub_cancel]

/-- **Remove of an absent fingerprint.** On a state representing `M` in
which the key's fingerprint is absent, `quotient_remove` answers
`.NotPresent` and returns the storage unchanged. -/
theorem quotient_remove_absent (storage : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hzero : M (qfQuot cfg hash) (qfRem cfg hash) = 0) :
    quotient_remove storage cfg hash fuel = some (.Err .NotPresent, storage) := by
  obtain ⟨-, ⟨z, hz, hz0⟩, hall⟩ := hrep
  obtain ⟨Q, P, R, L, hM⟩ := hall z hz hz0
  have F : Frame cfg (qfSlots cfg).toNat z := ⟨hv, rfl, hz⟩
  obtain ⟨j, hj, hjq, hjn⟩ := slot_of F (qfQuot cfg hash) (qfQuot_lt cfg hash hv)
  have hcellj : cell storage (qfSlots cfg).toNat z j =
      storage.getD (qfQuot cfg hash).toNat 0 := by unfold cell; rw [hjn]
  have hiff := mult_pos F L (qfQuot cfg hash) (qfRem cfg hash) j hj hjn
  have hno : ¬ ∃ i, i < total ∧ Q i = j ∧ R i = qfRem cfg hash := by
    intro h
    have := hiff.mpr h
    rw [← hM, hzero] at this
    exact absurd this (Nat.lt_irrefl 0)
  by_cases hocc : storage.getD (qfQuot cfg hash).toNat 0 &&& 1 = 0
  · exact quotient_remove_unoccupied storage cfg hash fuel hv had hocc
  · have hex : ∃ i, i < total ∧ Q i = j := by
      apply (L.occ j hj).mp; rw [hcellj]; exact hocc
    obtain ⟨start, s, hrs, hfv, hbool⟩ := lookup_layout F L j (qfRem cfg hash) hex fuel hf
    rw [hjq] at hrs
    rw [decide_eq_false hno] at hbool
    exact remove_code_absent storage cfg hash fuel hv had hocc start s hrs hfv hbool

/-- **`quotient_remove` on a state satisfying the invariant.** If the key's
fingerprint is present the call returns `.Ok true` and a state representing
the multiset minus one copy of it; if it is absent the call returns
`.NotPresent` and the storage unchanged. With the invalid-configuration and
short-storage frames of `ProbabilisticFiltersQuotientLaws.lean` this covers
every outcome. -/
theorem quotient_remove_correct (storage : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    (0 < M (qfQuot cfg hash) (qfRem cfg hash) →
      ∃ st', quotient_remove storage cfg hash fuel = some (.Ok true, st') ∧ qfAdequate st' cfg ∧
        QfRep st' cfg (total - 1)
          (fun q r => M q r - if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0)) ∧
    (M (qfQuot cfg hash) (qfRem cfg hash) = 0 →
      quotient_remove storage cfg hash fuel = some (.Err .NotPresent, storage)) :=
  ⟨quotient_remove_present storage cfg hash fuel total M hv had hrep hf,
    quotient_remove_absent storage cfg hash fuel total M hv had hrep hf⟩

/-- `.NotPresent` exactly when the fingerprint is absent. -/
theorem quotient_remove_not_present_iff (storage : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    quotient_remove storage cfg hash fuel = some (.Err .NotPresent, storage) ↔
      M (qfQuot cfg hash) (qfRem cfg hash) = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hne
    obtain ⟨st', h', -⟩ :=
      quotient_remove_present storage cfg hash fuel total M hv had hrep hf (by omega)
    have := (Prod.mk.inj (Option.some.inj (h.symm.trans h'))).1
    exact absurd this (by simp)
  · exact quotient_remove_absent storage cfg hash fuel total M hv had hrep hf

/-- **Every `.Ok true` remove preserves the invariant.** The outcome as the
hypothesis: if `quotient_remove` answers `.Ok true` on a state representing
`M`, the key's fingerprint was present and the storage returned represents
`M` minus one copy of it. -/
theorem quotient_remove_ok (storage st' : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hrem : quotient_remove storage cfg hash fuel = some (.Ok true, st')) :
    0 < M (qfQuot cfg hash) (qfRem cfg hash) ∧ qfAdequate st' cfg ∧
      QfRep st' cfg (total - 1)
        (fun q r => M q r - if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) := by
  by_cases hpos : 0 < M (qfQuot cfg hash) (qfRem cfg hash)
  · obtain ⟨st'', h', had', hrep'⟩ :=
      quotient_remove_present storage cfg hash fuel total M hv had hrep hf hpos
    have hst : st'' = st' := (Prod.mk.inj (Option.some.inj (h'.symm.trans hrem))).2
    rw [hst] at had' hrep'
    exact ⟨hpos, had', hrep'⟩
  · have h' := quotient_remove_absent storage cfg hash fuel total M hv had hrep hf (by omega)
    have := (Prod.mk.inj (Option.some.inj (h'.symm.trans hrem))).1
    exact absurd this (by simp)

/-- **A remove does not touch another fingerprint.** After a successful
`quotient_remove`, `quotient_contains` of a key with a different fingerprint
answers what it answered before. -/
theorem quotient_remove_preserves_other (storage st' : Array UInt16) (cfg : Quotient)
    (hash other : UInt64) (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hrem : quotient_remove storage cfg hash fuel = some (.Ok true, st'))
    (hne : ¬ (qfQuot cfg other = qfQuot cfg hash ∧ qfRem cfg other = qfRem cfg hash)) :
    quotient_contains st' cfg other fuel = quotient_contains storage cfg other fuel := by
  obtain ⟨-, had', hrep'⟩ := quotient_remove_ok storage st' cfg hash fuel total M hv had hrep hf hrem
  rw [quotient_contains_correct st' cfg other fuel _ _ hv had' hrep' hf,
    quotient_contains_correct storage cfg other fuel _ _ hv had hrep hf, if_neg hne, Nat.sub_zero]

end Main

/-! ## Histories of additions and removals -/

section Histories

/-- One operation of a history: add a key or remove a key. -/
inductive QfOp where
  | add (key : UInt64)
  | remove (key : UInt64)

/-- Hand-written driver (not extracted): `quotient_add` or `quotient_remove`
for each operation in turn, `none` unless every call answers `.Ok true`. -/
def qfRun (cfg : Quotient) (fuel : Nat) : List QfOp → Array UInt16 → Option (Array UInt16)
  | [], t => some t
  | .add k :: ops, t =>
    match quotient_add t cfg k fuel with
    | some (.Ok true, t') => qfRun cfg fuel ops t'
    | _ => none
  | .remove k :: ops, t =>
    match quotient_remove t cfg k fuel with
    | some (.Ok true, t') => qfRun cfg fuel ops t'
    | _ => none

/-- How many additions in the history have fingerprint `(q, r)`. -/
def qfAdds (cfg : Quotient) (q : UInt32) (r : UInt16) : List QfOp → Nat
  | [] => 0
  | .add k :: ops => (if q = qfQuot cfg k ∧ r = qfRem cfg k then 1 else 0) + qfAdds cfg q r ops
  | .remove _ :: ops => qfAdds cfg q r ops

/-- How many removals in the history have fingerprint `(q, r)`. -/
def qfRemoves (cfg : Quotient) (q : UInt32) (r : UInt16) : List QfOp → Nat
  | [] => 0
  | .add _ :: ops => qfRemoves cfg q r ops
  | .remove k :: ops =>
    (if q = qfQuot cfg k ∧ r = qfRem cfg k then 1 else 0) + qfRemoves cfg q r ops

/-- The number of additions in the history. -/
def qfAddOps : List QfOp → Nat
  | [] => 0
  | .add _ :: ops => 1 + qfAddOps ops
  | .remove _ :: ops => qfAddOps ops

/-- The number of removals in the history. -/
def qfRemoveOps : List QfOp → Nat
  | [] => 0
  | .add _ :: ops => qfRemoveOps ops
  | .remove _ :: ops => 1 + qfRemoveOps ops

/-- A state in which some fingerprint is present represents at least one. -/
theorem qfRep_pos (st : Array UInt16) (cfg : Quotient) (total : Nat) (M : UInt32 → UInt16 → Nat)
    (hrep : QfRep st cfg total M) (q : UInt32) (r : UInt16) (hpos : 0 < M q r) : 0 < total := by
  obtain ⟨-, ⟨z, hz, hz0⟩, hall⟩ := hrep
  obtain ⟨Q, P, R, -, hM⟩ := hall z hz hz0
  rw [hM] at hpos
  unfold mult at hpos
  obtain ⟨i, hi, -⟩ := (cntP_pos _ _).mp hpos
  omega

/-- **Histories of additions and removals keep the invariant.** After any
list of successful additions and removals (`qfRun`) from a state
representing `M`, the final state satisfies the invariant, and the multiset
it represents is `M` plus the additions minus the removals, fingerprint by
fingerprint (no subtraction is truncated: a removal succeeds only on a
present fingerprint). -/
theorem qfRun_rep (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    ∀ (ops : List QfOp) (st st' : Array UInt16) (total : Nat) (M : UInt32 → UInt16 → Nat),
      qfAdequate st cfg → QfRep st cfg total M → qfRun cfg fuel ops st = some st' →
      qfAdequate st' cfg ∧ ∃ total' M', QfRep st' cfg total' M' ∧
        total' + qfRemoveOps ops = total + qfAddOps ops ∧
        ∀ q r, M' q r + qfRemoves cfg q r ops = M q r + qfAdds cfg q r ops := by
  intro ops
  induction ops with
  | nil =>
    intro st st' total M had hrep hrun
    have hst : st = st' := Option.some.inj hrun
    rw [← hst]
    exact ⟨had, total, M, hrep, rfl, fun _ _ => rfl⟩
  | cons op ops ih =>
    intro st st' total M had hrep hrun
    cases op with
    | add key =>
      obtain ⟨t', hadd, hrest⟩ : ∃ t', quotient_add st cfg key fuel = some (.Ok true, t') ∧
          qfRun cfg fuel ops t' = some st' := by
        unfold qfRun at hrun
        split at hrun
        · rename_i t' heq; exact ⟨t', heq, hrun⟩
        · exact absurd hrun (by simp)
      obtain ⟨had', hrep'⟩ := quotient_add_ok st t' cfg key fuel total M hv had hrep hf hadd
      obtain ⟨hadq, total', M', hrep'', htot, hM⟩ := ih t' st' _ _ had' hrep' hrest
      refine ⟨hadq, total', M', hrep'', ?_, fun q r => ?_⟩
      · show total' + qfRemoveOps ops = total + (1 + qfAddOps ops)
        omega
      · have h1 : M' q r + qfRemoves cfg q r ops =
            (M q r + if q = qfQuot cfg key ∧ r = qfRem cfg key then 1 else 0) +
              qfAdds cfg q r ops := hM q r
        show M' q r + qfRemoves cfg q r ops = M q r +
          ((if q = qfQuot cfg key ∧ r = qfRem cfg key then 1 else 0) + qfAdds cfg q r ops)
        omega
    | remove key =>
      obtain ⟨t', hrem, hrest⟩ : ∃ t', quotient_remove st cfg key fuel = some (.Ok true, t') ∧
          qfRun cfg fuel ops t' = some st' := by
        unfold qfRun at hrun
        split at hrun
        · rename_i t' heq; exact ⟨t', heq, hrun⟩
        · exact absurd hrun (by simp)
      obtain ⟨hpos, had', hrep'⟩ :=
        quotient_remove_ok st t' cfg key fuel total M hv had hrep hf hrem
      have htotal := qfRep_pos st cfg total M hrep _ _ hpos
      obtain ⟨hadq, total', M', hrep'', htot, hM⟩ := ih t' st' _ _ had' hrep' hrest
      refine ⟨hadq, total', M', hrep'', ?_, fun q r => ?_⟩
      · show total' + (1 + qfRemoveOps ops) = total + qfAddOps ops
        omega
      · have h1 : M' q r + qfRemoves cfg q r ops =
            (M q r - if q = qfQuot cfg key ∧ r = qfRem cfg key then 1 else 0) +
              qfAdds cfg q r ops := hM q r
        show M' q r +
          ((if q = qfQuot cfg key ∧ r = qfRem cfg key then 1 else 0) + qfRemoves cfg q r ops) =
            M q r + qfAdds cfg q r ops
        by_cases hc : q = qfQuot cfg key ∧ r = qfRem cfg key
        · rw [if_pos hc] at h1 ⊢
          have : 0 < M q r := by rw [hc.1, hc.2]; exact hpos
          omega
        · rw [if_neg hc] at h1 ⊢
          omega

/-- **Lookup after a history.** After any list of successful additions and
removals from a state representing `M`, `quotient_contains` answers `true`
exactly when the key's fingerprint was in `M` or added more often than it
was removed: when its multiplicity is positive. -/
theorem qfRun_contains (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (ops : List QfOp) (st st' : Array UInt16)
    (total : Nat) (M : UInt32 → UInt16 → Nat) (had : qfAdequate st cfg)
    (hrep : QfRep st cfg total M) (hrun : qfRun cfg fuel ops st = some st') (key : UInt64) :
    quotient_contains st' cfg key fuel =
      some (.Ok (decide (qfRemoves cfg (qfQuot cfg key) (qfRem cfg key) ops <
        M (qfQuot cfg key) (qfRem cfg key) + qfAdds cfg (qfQuot cfg key) (qfRem cfg key) ops))) := by
  obtain ⟨had', total', M', hrep', -, hM⟩ :=
    qfRun_rep cfg fuel hv hf ops st st' total M had hrep hrun
  rw [quotient_contains_correct st' cfg key fuel _ _ hv had' hrep' hf]
  have := hM (qfQuot cfg key) (qfRem cfg key)
  exact congrArg (fun b => some (Result_Bool_Error.Ok b)) (decide_eq_decide.mpr (by omega))

/-- **No false negatives in a history.** A key whose fingerprint was added
more often than it was removed is found. -/
theorem qfRun_no_false_negatives (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (ops : List QfOp) (st st' : Array UInt16)
    (total : Nat) (M : UInt32 → UInt16 → Nat) (had : qfAdequate st cfg)
    (hrep : QfRep st cfg total M) (hrun : qfRun cfg fuel ops st = some st') (key : UInt64)
    (hmore : qfRemoves cfg (qfQuot cfg key) (qfRem cfg key) ops <
      qfAdds cfg (qfQuot cfg key) (qfRem cfg key) ops) :
    quotient_contains st' cfg key fuel = some (.Ok true) := by
  rw [qfRun_contains cfg fuel hv hf ops st st' total M had hrep hrun key]
  exact congrArg (fun b => some (Result_Bool_Error.Ok b)) (decide_eq_true (by omega))

/-- **Histories from a reset filter.** After `quotient_reset` and any list
of successful additions and removals, the state satisfies the invariant and
a key is found exactly when its fingerprint was added more often than it
was removed. -/
theorem qfRun_reset_contains (storage : Array UInt16) (cfg : Quotient) (fuel : Nat)
    (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (ops : List QfOp) :
    ∃ out, quotient_reset storage cfg fuel = some (.Ok (qfSlots cfg + 2), out) ∧
      ∀ st', qfRun cfg fuel ops out = some st' →
        QfInv st' cfg ∧
        ∀ key, quotient_contains st' cfg key fuel =
          some (.Ok (decide (qfRemoves cfg (qfQuot cfg key) (qfRem cfg key) ops <
            qfAdds cfg (qfQuot cfg key) (qfRem cfg key) ops))) := by
  have hb := qfSlots_bounds cfg hv
  obtain ⟨out, hreset, hado, hrepo⟩ := quotient_reset_rep storage cfg fuel hv had (by omega)
  refine ⟨out, hreset, fun st' hrun => ?_⟩
  obtain ⟨-, total', M', hrep', -, -⟩ :=
    qfRun_rep cfg fuel hv hf ops out st' 0 _ hado hrepo hrun
  refine ⟨⟨total', M', hrep'⟩, fun key => ?_⟩
  rw [qfRun_contains cfg fuel hv hf ops out st' 0 _ hado hrepo hrun key, Nat.zero_add]

/-- A state representing no fingerprint has every slot zero. -/
theorem qfRep_zero_slots (st : Array UInt16) (cfg : Quotient) (M : UInt32 → UInt16 → Nat)
    (hrep : QfRep st cfg 0 M) : ∀ i, i < (qfSlots cfg).toNat → st.getD i 0 = 0 := by
  obtain ⟨-, ⟨z, hz, hz0⟩, hall⟩ := hrep
  obtain ⟨Q, P, R, L, -⟩ := hall z hz hz0
  intro i hi
  obtain ⟨o, ho, hoz⟩ := offset_of _ z i hz hi
  have := L.unused o ho (fun i hi => by omega)
  unfold cell at this
  rwa [hoz] at this

/-- **Removing everything restores the empty table.** After `quotient_reset`
and a list of successful additions and removals with as many removals as
additions, every slot is zero and the stored count is zero, whatever the
order. -/
theorem qfRun_reset_balanced (storage : Array UInt16) (cfg : Quotient) (fuel : Nat)
    (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (ops : List QfOp)
    (hbal : qfAddOps ops = qfRemoveOps ops) :
    ∃ out, quotient_reset storage cfg fuel = some (.Ok (qfSlots cfg + 2), out) ∧
      ∀ st', qfRun cfg fuel ops out = some st' →
        (qfCount st' cfg).toNat = 0 ∧ ∀ i, i < (qfSlots cfg).toNat → st'.getD i 0 = 0 := by
  have hb := qfSlots_bounds cfg hv
  obtain ⟨out, hreset, hado, hrepo⟩ := quotient_reset_rep storage cfg fuel hv had (by omega)
  refine ⟨out, hreset, fun st' hrun => ?_⟩
  obtain ⟨-, total', M', hrep', htot, -⟩ :=
    qfRun_rep cfg fuel hv hf ops out st' 0 _ hado hrepo hrun
  have h0 : total' = 0 := by omega
  rw [h0] at hrep'
  exact ⟨hrep'.1, qfRep_zero_slots st' cfg M' hrep'⟩

end Histories

end Oak.Stdlib.ProbabilisticFilters.QuotientRemove
