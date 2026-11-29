import Oak.Stdlib.CrdtDotsMutatorRefinement

/-!
# Oak.Stdlib.CrdtDotsAssignRefinement — the dot store's entry mutators and delta application

Continues `CrdtDotsMutatorRefinement.lean` over the same extraction, for
every input, by induction over the fuel of each extracted loop.

* **`dots_assign`, every outcome** (`dots_assign_spec`). For a range
  `lo ≤ hi ≤ count` inside the storage, span lengths below `2 ^ 32` and
  fuel above `count + 1`: `Err(.ActorOutOfRange)`, `Err(.Overflow)` or
  `Err(.Full)` (`AssignFull`) with the entries, the vector and `dead`
  unchanged, each exactly when the source says; otherwise `Ok` with the
  delta — the new entry `(key, nextDot vv actor)`, the new count — the
  live entries `old[0, lo) ++ [entry] ++ old[hi, count)`, the storage past
  them untouched, the actor's vector word advanced by one, and (with
  `record`) the removed entries at the front of `dead`. The proof covers
  the recording loop, `dots_shift_up` and both paths of `dots_shift_down`
  (`dots_shift_up_spec`, `dots_shift_down_spec`).
* **`dots_assign` refines the model** (`dots_assign_refines`). Under
  `DotsChecked` on the state before (what `dots_valid` checks), the
  callers' sort guarantee, a range that holds exactly the entries whose key
  satisfies `drop`, and a cloud without a dot of `actor`: the state after
  (`assignState`) satisfies `DotsChecked` again (`assignState_checked`)
  and denotes `DotStore.assign` under the new dot (`assignState_refines`),
  and the new dot was not in the context (`nextDot_fresh`).
  `assignState_checked` needs less about the cloud than the caller's
  precondition: only that it does not hold the dot after the new one,
  which is what `dots_assign_not_compact` exhibits.

* **`dots_clear`, every outcome, and the model** (`dots_clear_spec`,
  `dots_clear_refines`). Under the same conventions: `Err(.Full)` with
  nothing written exactly when `record` is set and `dead` is shorter than
  the range; otherwise `Ok` with a delta without a live entry, the live
  entries `old[0, lo) ++ old[hi, count)`, the storage past them untouched
  and the removed entries recorded. For a `DotsChecked` state and a range
  that holds exactly the entries whose key satisfies `drop`, the state
  after (`clearState`) satisfies `DotsChecked` (`clearState_checked`) and
  denotes `DotStore.clear` (`clearState_refines`).

* **`dots_apply_delta`, every outcome** (`dots_apply_delta_spec`,
  `dots_apply_delta_shape`). For a `DotsChecked` state, span lengths below
  `2 ^ 32`, fewer than `2 ^ 32 - 1` dead entries and fuel above the three
  lengths plus three: `Err(.ActorOutOfRange)` exactly when a delta dot
  names an actor outside the vector, otherwise `Err(.Full)` exactly when
  `DeltaFull` holds, each with nothing written; otherwise `Ok` and a live
  state that is `Applied`: `DotsChecked` again, the old entries not listed
  dead plus the live entry when it is fresh, the context enlarged by
  exactly the delta's dots. The proof covers the checking loop
  (`apply_loop1`), the applying loop (`apply_loop2`), `dots_seek`,
  `dots_find` and `ctx_contains_span`.
* **`ctx_add`'s conditions at its two call sites.** The actor of every dot
  passed to `ctx_add` is in the vector. `count < cloud.size`, the
  hypothesis of `ctx_add_spec`, is *not* established: `dots_apply_delta`
  calls `ctx_add` with a full cloud whenever the dot takes no cloud word
  (`dots_apply_delta_live_dead` runs with empty cloud storage). What it
  establishes, and what `ctx_add` needs, is room for a dot that takes a
  cloud word (`NeedsRoom`): `ctx_add_room` is `ctx_add_spec` under that
  weaker hypothesis, and `apply_loop2` carries the count of such dots
  (`needCount`) as its invariant.
* **`dots_apply_delta` refines the model's delta join**
  (`dots_apply_delta_refines`, `Applied.refines`): the state after denotes
  `DotStore.join` of the state before with the delta (`deltaOf`), for a
  delta whose dots name one event each — a state entry that shares its
  dot with the live entry or a dead entry has that entry's key, and the
  live entry is not listed dead. `dots_apply_delta_two_keys` and
  `dots_apply_delta_live_dead` are kernel-checked inputs outside those
  conditions on which `dots_apply_delta` and `dots_merge` differ.
* **Sequence 0** (`dots_apply_delta_seq_zero`, from
  `dots_apply_delta_covered`, for every input and fuel): a live entry
  whose dot the vector covers — in particular one with sequence number 0
  and an actor of the vector — is not inserted, and the dead dots are
  still applied.

* **The delta-mutator law over the extraction**
  (`dots_assign_eq_apply_delta`, `dots_clear_eq_apply_delta`). Under the
  hypotheses of `dots_assign_refines` or `dots_clear_refines` with
  `record` set, a state in which a dot is attached to one key
  (`DotsFunctional`, which `dots_valid` does not check) and a range of
  fewer than `2 ^ 32 - 1` entries: `dots_apply_delta`, given the state the
  mutator started from, the delta's live entry and the entries the
  mutator recorded in `dead`, returns `Ok` and leaves the same entries,
  vector and cloud as the mutator.

* **The public wrappers.** Direct compositions of one `dots_assign` or
  `dots_clear` with a shape check and range searches that do not write
  (`key_range`: `dots_lower` and `dots_upper` return the range of a key):
  the register (`mvreg_write_delta_refines`, `mvreg_write_refines`:
  `DotStore.assign` dropping every sibling), the add-wins set
  (`awset_add_delta_refines`, `awset_add_refines`: `DotStore.add`;
  `awset_remove_delta_refines`, `awset_remove_refines`:
  `DotStore.remove`), the flags (`ewflag_enable_eq`, `dwflag_disable_eq`,
  `ewflag_disable_eq`, `dwflag_enable_eq`: `mvreg_write` and
  `awset_remove` at key 0) and the set-valued map
  (`ormap_set_add_delta_eq` and the three others: the `awset` functions
  at the packed key `ormapKey`). Also direct, with no corollary stated
  here because they need the key packing: `rwset_event` and its four
  wrappers, `ormap_put_event` and its two, `ormap_remove_delta`,
  `ormap_remove`. Not direct: `ormap_counter_event` and its two wrappers.

Not here: the remove-wins set's and the map's wrappers against the model,
and `ormap_counter_inc`.
-/

namespace Oak.Stdlib.Crdt.DotsAssignRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.DotsMutatorRefinement

/-! ## Shifting entries -/

/-- The loop of `dots_shift_up`: positions `1..j` of the window receive
their left neighbors, from the top down; `j` is the loop index plus one. -/
theorem dots_shift_up_loop (entries : Array Dotted) (w_lo : Nat) (fuel : Nat) :
    ∀ (j : Nat) (w : Array Dotted) (k : UInt32), w.size < 2 ^ 32 →
    (k.toNat + 1) % 2 ^ 32 = j → j < w.size → j < fuel →
    ∃ w' k', dots_shift_up.loop1 entries w w_lo k fuel = some (entries, w', k') ∧
      w'.size = w.size ∧
      ∀ p, w'.getD p default = if 1 ≤ p ∧ p ≤ j then w.getD (p - 1) default else w.getD p default := by
  induction fuel with
  | zero => intro j w k _ _ _ hf; omega
  | succ fuel ih =>
    intro j w k hw hk hj hf
    unfold dots_shift_up.loop1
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
        (w.setIfInBounds (k + 1).toNat (w.getD k.toNat default)) (k - 1)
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

/-- **`dots_shift_up` moves `entries[at, count)` up by one.** -/
theorem dots_shift_up_spec (entries : Array Dotted) (at_ count : UInt32) (hs : entries.size < 2 ^ 32)
    (hat : at_.toNat ≤ count.toNat) (hcount : count.toNat < entries.size) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ out, dots_shift_up entries at_ count fuel = some ((), out) ∧ out.size = entries.size ∧
      ∀ p, out.getD p default =
        if at_.toNat < p ∧ p ≤ count.toNat then entries.getD (p - 1) default else entries.getD p default := by
  unfold dots_shift_up
  by_cases hlt : at_.toNat < count.toNat
  · have hc1 : decide (at_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
    have hc2 : decide (count < entries.size.toUInt32) = true :=
      decide_eq_true ((lt_size_iff entries hs count).mpr hcount)
    have hcount1 := toNat_succ count (by omega)
    have hwsz : (entries.extract at_.toNat (count + 1).toNat).size = count.toNat + 1 - at_.toNat := by
      rw [hcount1]; simp; omega
    have hw32 := size_toUInt32 (entries.extract at_.toNat (count + 1).toNat) (by rw [hwsz]; omega)
    have hc3 : decide ((entries.extract at_.toNat (count + 1).toNat).size.toUInt32 ≥ 2) = true := by
      apply decide_eq_true
      show (2 : UInt32) ≤ _
      rw [UInt32.le_iff_toNat_le, hw32, hwsz]; show 2 ≤ _; omega
    have hk : ((entries.extract at_.toNat (count + 1).toNat).size.toUInt32 - 2).toNat =
        count.toNat - 1 - at_.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, hw32, hwsz]; show 2 ≤ _; omega), hw32, hwsz]
      show _ - 2 = _; omega
    obtain ⟨w', k', heq, hsz, hread⟩ := dots_shift_up_loop entries at_.toNat fuel
      (count.toNat - at_.toNat) (entries.extract at_.toNat (count + 1).toNat) _
      (by rw [hwsz]; omega) (by rw [hk]; omega) (by rw [hwsz]; omega) (by omega)
    simp only [hc1, hc2, hc3, Bool.and_self, ↓reduceIte, Option.bind_eq_bind, heq, Option.bind_some,
      Option.pure_def]
    have hw' : at_.toNat + w'.size ≤ entries.size := by rw [hsz, hwsz]; omega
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
    refine ⟨entries, rfl, rfl, fun p => ?_⟩
    rw [if_neg (by omega)]

/-- The window loop of `dots_shift_down` (gap one): positions from `i` to
the last but one receive their right neighbors. -/
theorem dots_shift_down_loop1 (entries : Array Dotted) (w_lo : Nat) (fuel : Nat) :
    ∀ (w : Array Dotted) (i : UInt32), w.size < 2 ^ 32 → 1 ≤ w.size → i.toNat ≤ w.size - 1 →
    w.size - i.toNat < fuel →
    ∃ w' i', dots_shift_down.loop1 entries w w_lo i fuel = some (entries, w', i') ∧
      w'.size = w.size ∧
      ∀ p, w'.getD p default = if i.toNat ≤ p ∧ p < w.size - 1 then w.getD (p + 1) default else w.getD p default := by
  induction fuel with
  | zero => intro w i _ _ _ hf; omega
  | succ fuel ih =>
    intro w i hw h1 hi hf
    unfold dots_shift_down.loop1
    have hm : (w.size.toUInt32 - 1).toNat = w.size - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, size_toUInt32 w hw]; show 1 ≤ w.size; omega), size_toUInt32 w hw]
      rfl
    by_cases hlt : i.toNat < w.size - 1
    · have hc : decide (i < w.size.toUInt32 - 1) = true := by
        apply decide_eq_true; rw [UInt32.lt_iff_toNat_lt, hm]; exact hlt
      simp only [hc, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨w', i', heq, hsz, hread⟩ := ih (w.setIfInBounds i.toNat (w.getD (i + 1).toNat default)) (i + 1)
        (by rw [Array.size_setIfInBounds]; exact hw) (by rw [Array.size_setIfInBounds]; exact h1)
        (by rw [Array.size_setIfInBounds]; omega) (by rw [Array.size_setIfInBounds]; omega)
      refine ⟨w', i', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, Array.size_setIfInBounds, getD_set, getD_set]
      by_cases hp : i.toNat + 1 ≤ p ∧ p < w.size - 1
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpi : p = i.toNat
        · rw [if_pos ⟨hpi.symm, by omega⟩, if_pos (by omega), hpi]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hc : decide (i < w.size.toUInt32 - 1) = false := by
        apply decide_eq_false; rw [UInt32.lt_iff_toNat_lt, hm]; exact hlt
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨w, i, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

/-- The general loop of `dots_shift_down`: positions `i - gap` up to
`count - gap` receive the entries `gap` places to their right. -/
theorem dots_shift_down_loop2 (count gap : UInt32) (fuel : Nat) :
    ∀ (entries : Array Dotted) (i : UInt32), gap.toNat ≤ i.toNat → i.toNat ≤ count.toNat →
    count.toNat ≤ entries.size → count.toNat - i.toNat < fuel →
    ∃ out i', dots_shift_down.loop2 entries count gap i fuel = some (out, i') ∧
      out.size = entries.size ∧
      ∀ p, out.getD p default =
        if i.toNat - gap.toNat ≤ p ∧ p < count.toNat - gap.toNat then entries.getD (p + gap.toNat) default
        else entries.getD p default := by
  induction fuel with
  | zero => intro entries i _ _ _ hf; omega
  | succ fuel ih =>
    intro entries i hg hi hc hf
    unfold dots_shift_down.loop2
    by_cases hlt : i.toNat < count.toNat
    · have hcd : decide (i < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hcd, ↓reduceIte]
      have hclt := count.toNat_lt
      have hi1 := toNat_succ i (by omega)
      have hsub : (i - gap).toNat = i.toNat - gap.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hg)
      obtain ⟨out, i', heq, hsz, hread⟩ := ih (entries.setIfInBounds (i - gap).toNat (entries.getD i.toNat default))
        (i + 1) (by omega) (by omega) (by rw [Array.size_setIfInBounds]; exact hc) (by omega)
      refine ⟨out, i', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, hsub, getD_set, getD_set]
      by_cases hp : i.toNat + 1 - gap.toNat ≤ p ∧ p < count.toNat - gap.toNat
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpi : p = i.toNat - gap.toNat
        · rw [if_pos ⟨hpi.symm, by omega⟩, if_pos (by omega)]
          congr 1; omega
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hcd : decide (i < count) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨entries, i, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

/-- **`dots_shift_down` closes a gap**: the entries from `from` to `count`
move `gap` places down; the entries below `from - gap` and those from
`count - gap` on stay. -/
theorem dots_shift_down_spec (entries : Array Dotted) (from_ count gap : UInt32)
    (hs : entries.size < 2 ^ 32) (hg : gap.toNat ≤ from_.toNat) (hfc : from_.toNat ≤ count.toNat)
    (hcs : count.toNat ≤ entries.size) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ out, dots_shift_down entries from_ count gap fuel = some ((), out) ∧ out.size = entries.size ∧
      (∀ p, p < from_.toNat - gap.toNat → out.getD p default = entries.getD p default) ∧
      (∀ p, from_.toNat - gap.toNat ≤ p → p < count.toNat - gap.toNat →
        out.getD p default = entries.getD (p + gap.toNat) default) ∧
      (∀ p, count.toNat - gap.toNat ≤ p → out.getD p default = entries.getD p default) := by
  unfold dots_shift_down
  by_cases hguard : gap.toNat ≠ 0 ∧ from_.toNat < count.toNat
  · obtain ⟨hg0, hlt⟩ := hguard
    have hc1 : (gap != 0) = true := by
      rw [bne_iff_ne]; intro h; rw [h] at hg0; exact hg0 rfl
    have hc2 : decide (gap ≤ from_) = true := decide_eq_true (UInt32.le_iff_toNat_le.mpr hg)
    have hc3 : decide (from_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
    have hc4 : decide (count ≤ entries.size.toUInt32) = true := by
      apply decide_eq_true; rw [UInt32.le_iff_toNat_le, size_toUInt32 entries hs]; exact hcs
    simp only [hc1, hc2, hc3, hc4, Bool.and_self, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
    by_cases hg1 : gap = 1
    · subst hg1
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [h1] at hg hg0 ⊢
      have hfrom := toNat_pred from_ hg
      have hwsz : (entries.extract (from_ - 1).toNat count.toNat).size = count.toNat - (from_.toNat - 1) := by
        rw [hfrom]; simp; omega
      have hw32 := size_toUInt32 (entries.extract (from_ - 1).toNat count.toNat) (by rw [hwsz]; omega)
      have hc5 : decide ((entries.extract (from_ - 1).toNat count.toNat).size.toUInt32 ≥ 1) = true := by
        apply decide_eq_true
        show (1 : UInt32) ≤ _
        rw [UInt32.le_iff_toNat_le, hw32, hwsz, h1]; omega
      obtain ⟨w', i', heq, hsz, hread⟩ := dots_shift_down_loop1 entries (from_ - 1).toNat fuel
        (entries.extract (from_ - 1).toNat count.toNat) 0 (by rw [hwsz]; omega) (by rw [hwsz]; omega)
        (by simp) (by rw [hwsz]; simp; omega)
      simp only [beq_self_eq_true, ↓reduceIte, hc5, heq, Option.bind_some]
      have hw' : (from_ - 1).toNat + w'.size ≤ entries.size := by rw [hsz, hwsz, hfrom]; omega
      have hrd : ∀ p, (((entries.extract 0 (from_ - 1).toNat ++ w') ++
            entries.extract ((from_ - 1).toNat + w'.size) entries.size).extract 0 (from_ - 1).toNat ++ w' ++
          (((entries.extract 0 (from_ - 1).toNat ++ w') ++
            entries.extract ((from_ - 1).toNat + w'.size) entries.size).extract
              ((from_ - 1).toNat + w'.size)
              ((entries.extract 0 (from_ - 1).toNat ++ w') ++
                entries.extract ((from_ - 1).toNat + w'.size) entries.size).size)).getD p default =
          if (from_ - 1).toNat ≤ p ∧ p < (from_ - 1).toNat + w'.size then w'.getD (p - (from_ - 1).toNat) default
          else entries.getD p default := by
        intro p
        rw [getD_window _ _ _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), getD_window _ _ _ _ _ hw']
        by_cases hp : (from_ - 1).toNat ≤ p ∧ p < (from_ - 1).toNat + w'.size
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp]
      refine ⟨_, rfl, ?_, fun p hp => ?_, fun p hp1 hp2 => ?_, fun p hp => ?_⟩
      · rw [window_size _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), window_size _ _ _ hw']
      · rw [hrd, if_neg (by rw [hfrom]; omega)]
      · rw [hrd, hsz, hwsz, hfrom, if_pos (by omega), hread, hwsz, if_pos (by simp; omega),
          getD_extract _ _ _ _ _ hcs (by rw [hfrom]; omega), hfrom]
        congr 1; omega
      · rw [hrd, hsz, hwsz, hfrom]
        by_cases hpc : p = count.toNat - 1
        · rw [if_pos (by omega), hread, hwsz, if_neg (by simp; omega),
            getD_extract _ _ _ _ _ hcs (by rw [hfrom]; omega), hfrom]
          congr 1; omega
        · rw [if_neg (by omega)]
    · have hc5 : (gap == 1) = false := beq_false_of_ne hg1
      obtain ⟨out, i', heq, hsz, hread⟩ := dots_shift_down_loop2 count gap fuel entries from_ hg hfc hcs
        (by omega)
      simp only [hc5, Bool.false_eq_true, ↓reduceIte, heq, Option.bind_some]
      refine ⟨out, rfl, hsz, fun p hp => ?_, fun p hp1 hp2 => ?_, fun p hp => ?_⟩
      · rw [hread, if_neg (by omega)]
      · rw [hread, if_pos ⟨hp1, hp2⟩]
      · rw [hread, if_neg (by omega)]
  · have hcond : ((((gap != 0) && decide (gap ≤ from_)) && decide (from_ < count)) &&
        decide (count ≤ entries.size.toUInt32)) = false := by
      by_cases hg0 : gap.toNat = 0
      · have : gap = 0 := UInt32.toNat.inj hg0
        simp [this]
      · have hnl : decide (from_ < count) = false :=
          decide_eq_false (fun h => hguard ⟨hg0, UInt32.lt_iff_toNat_lt.mp h⟩)
        simp [hnl]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    refine ⟨entries, rfl, rfl, fun p _ => rfl, fun p hp1 hp2 => ?_, fun p _ => rfl⟩
    by_cases hg0 : gap.toNat = 0
    · rw [hg0]; rfl
    · exfalso; exact hguard ⟨hg0, by omega⟩

/-! ## Reading results back as lists -/

/-- The live prefix after the range `[lo, hi)` of the first `n` elements is
replaced by one element. -/
theorem take_eq_insert {α : Type} (xs out : Array α) (d x : α) (lo hi n m : Nat) (hlo : lo ≤ hi)
    (hhi : hi ≤ n) (hn : n ≤ xs.size) (hsz : out.size = xs.size) (hm : m = lo + 1 + (n - hi)) (hmle : m ≤ xs.size)
    (h1 : ∀ p, p < lo → out.getD p d = xs.getD p d) (h2 : out.getD lo d = x)
    (h3 : ∀ p, lo < p → p < m → out.getD p d = xs.getD (p + hi - (lo + 1)) d) :
    out.toList.take m = xs.toList.take lo ++ x :: (xs.toList.drop hi).take (n - hi) := by
  apply List.ext_getElem
  · simp; omega
  · intro p hp1 hp2
    have hp : p < m := by simp at hp1; omega
    rw [List.getElem_take, List.getElem_append]
    by_cases hpa : p < lo
    · have := h1 p hpa
      rw [getD_getElem out p d (by omega), getD_getElem xs p d (by omega)] at this
      have hlen : p < (xs.toList.take lo).length := by simp; omega
      rw [dif_pos hlen, List.getElem_take]
      simpa using this
    · have hlen : ¬ p < (xs.toList.take lo).length := by simp; omega
      rw [dif_neg hlen]
      have hll : (xs.toList.take lo).length = lo := by simp; omega
      by_cases hpl : p = lo
      · subst hpl
        have := h2
        rw [getD_getElem out p d (by omega)] at this
        simp only [hll, Nat.sub_self, List.getElem_cons_zero, Array.getElem_toList]
        exact this
      · have := h3 p (by omega) hp
        rw [getD_getElem out p d (by omega), getD_getElem xs _ d (by omega)] at this
        obtain ⟨q, hq⟩ : ∃ q, p - (xs.toList.take lo).length = q + 1 := ⟨p - lo - 1, by omega⟩
        simp only [hq, List.getElem_cons_succ, Array.getElem_toList, List.getElem_take,
          List.getElem_drop, this]
        congr 1; omega

/-- The live prefix after the range `[lo, hi)` of the first `n` elements is
removed. -/
theorem take_eq_remove {α : Type} (xs out : Array α) (d : α) (lo hi n : Nat) (hlo : lo ≤ hi)
    (hhi : hi ≤ n) (hn : n ≤ xs.size) (hsz : out.size = xs.size)
    (h1 : ∀ p, p < lo → out.getD p d = xs.getD p d)
    (h2 : ∀ p, lo ≤ p → p < n - (hi - lo) → out.getD p d = xs.getD (p + (hi - lo)) d) :
    out.toList.take (n - (hi - lo)) = xs.toList.take lo ++ (xs.toList.drop hi).take (n - hi) := by
  apply List.ext_getElem
  · simp; omega
  · intro p hp1 hp2
    have hp : p < n - (hi - lo) := by simp at hp1; omega
    rw [List.getElem_take, List.getElem_append]
    by_cases hpa : p < lo
    · have := h1 p hpa
      rw [getD_getElem out p d (by omega), getD_getElem xs p d (by omega)] at this
      have hlen : p < (xs.toList.take lo).length := by simp; omega
      rw [dif_pos hlen, List.getElem_take]
      simpa using this
    · have := h2 p (by omega) hp
      rw [getD_getElem out p d (by omega), getD_getElem xs _ d (by omega)] at this
      have hlen : ¬ p < (xs.toList.take lo).length := by simp; omega
      simp only [Array.getElem_toList] at this ⊢
      rw [dif_neg hlen, this]
      simp
      congr 1; omega

/-- A list is its part below `lo`, its range `[lo, hi)` and its part from
`hi` on. -/
theorem mem_three {α : Type} (l : List α) (lo hi : Nat) (hlo : lo ≤ hi) (x : α) (hx : x ∈ l) :
    x ∈ l.take lo ∨ x ∈ (l.drop lo).take (hi - lo) ∨ x ∈ l.drop hi := by
  have h1 := List.take_append_drop (hi - lo) (l.drop lo)
  rw [List.drop_drop, show lo + (hi - lo) = hi by omega] at h1
  rw [← List.take_append_drop lo l, ← h1] at hx
  simpa [List.mem_append] using hx

/-- A prefix that holds the slice `[lo, lo + n)` of another array. -/
theorem take_eq_slice {α : Type} (xs out : Array α) (d : α) (lo n : Nat) (hn : lo + n ≤ xs.size)
    (ho : n ≤ out.size) (h : ∀ p, p < n → out.getD p d = xs.getD (lo + p) d) :
    out.toList.take n = (xs.toList.drop lo).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro p hp1 _
    have hp : p < n := by simp at hp1; omega
    have := h p hp
    rw [getD_getElem out p d (by omega), getD_getElem xs _ d (by omega)] at this
    simpa using this

/-- Storage that reads the same from `n` on. -/
theorem drop_eq_of_getD {α : Type} (xs out : Array α) (d : α) (n : Nat) (hsz : out.size = xs.size)
    (h : ∀ p, n ≤ p → out.getD p d = xs.getD p d) : out.toList.drop n = xs.toList.drop n := by
  apply List.ext_getElem
  · simp; omega
  · intro p hp1 _
    have hp : n + p < xs.size := by simp at hp1; omega
    have := h (n + p) (by omega)
    rw [getD_getElem out _ d (by omega), getD_getElem xs _ d hp] at this
    simpa using this

/-! ## Recording the removed entries -/

theorem dead_loop_off (entries dead : Array Dotted) (lo removed i : UInt32) (fuel : Nat) :
    dots_assign.loop1 entries lo dead false removed i (fuel + 1) = some (dead, i) := by
  unfold dots_assign.loop1
  simp

/-- The recording loop: `dead[p]` receives `entries[lo + p]` for `p` from
`i` up to `removed`. -/
theorem dead_loop (entries : Array Dotted) (lo removed : UInt32)
    (hlr : lo.toNat + removed.toNat < 2 ^ 32) (fuel : Nat) :
    ∀ (dead : Array Dotted) (i : UInt32), i.toNat ≤ removed.toNat → removed.toNat ≤ dead.size →
    removed.toNat - i.toNat < fuel →
    ∃ dead' i', dots_assign.loop1 entries lo dead true removed i fuel = some (dead', i') ∧
      dead'.size = dead.size ∧
      ∀ p, dead'.getD p default =
        if i.toNat ≤ p ∧ p < removed.toNat then entries.getD (lo.toNat + p) default
        else dead.getD p default := by
  induction fuel with
  | zero => intro dead i _ _ hf; omega
  | succ fuel ih =>
    intro dead i hi hd hf
    unfold dots_assign.loop1
    by_cases hlt : i.toNat < removed.toNat
    · have hcd : decide (i < removed) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hcd, Bool.and_self, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      have hadd : (lo + i).toNat = lo.toNat + i.toNat := by rw [UInt32.toNat_add]; omega
      obtain ⟨dead', i', heq, hsz, hread⟩ := ih
        (dead.setIfInBounds i.toNat (entries.getD (lo + i).toNat default)) (i + 1) (by omega)
        (by rw [Array.size_setIfInBounds]; exact hd) (by omega)
      refine ⟨dead', i', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, getD_set, hadd]
      by_cases hp : i.toNat + 1 ≤ p ∧ p < removed.toNat
      · rw [if_pos hp, if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpi : p = i.toNat
        · rw [if_pos ⟨hpi.symm, by omega⟩, if_pos (by omega), hpi]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hcd : decide (i < removed) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨dead, i, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

/-- The recording loop from the start, with or without `record`. -/
theorem dead_loop_spec (entries dead : Array Dotted) (lo removed : UInt32) (record : Bool)
    (hlr : lo.toNat + removed.toNat ≤ entries.size) (he : entries.size < 2 ^ 32)
    (hrd : record = true → removed.toNat ≤ dead.size) (fuel : Nat) (hf : removed.toNat < fuel) :
    ∃ dead' i', dots_assign.loop1 entries lo dead record removed 0 fuel = some (dead', i') ∧
      dead'.size = dead.size ∧
      (record = true →
        dead'.toList.take removed.toNat = (entries.toList.drop lo.toNat).take removed.toNat ∧
        dead'.toList.drop removed.toNat = dead.toList.drop removed.toNat) ∧
      (record = false → dead' = dead) := by
  cases record with
  | false =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [dead_loop_off]
    exact ⟨dead, 0, rfl, rfl, fun h => absurd h (by simp), fun _ => rfl⟩
  | true =>
    obtain ⟨dead', i', heq, hsz, hread⟩ := dead_loop entries lo removed (by omega) fuel dead 0
      (Nat.zero_le _) (hrd rfl) (by simpa using hf)
    refine ⟨dead', i', heq, hsz, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by simp)⟩
    · apply take_eq_slice entries dead' default lo.toNat removed.toNat hlr (by rw [hsz]; exact hrd rfl)
      intro p hp
      rw [hread, if_pos ⟨Nat.zero_le _, hp⟩]
    · apply drop_eq_of_getD dead dead' default removed.toNat hsz
      intro p hp
      rw [hread, if_neg (by omega)]

/-! ## `dots_assign` -/

/-- The dot `dots_assign` mints for `actor`: its next sequence number. -/
def nextDot (vv : Array UInt64) (actor : UInt32) : UInt64 :=
  (actor.toUInt64 <<< (48 : UInt64)) ||| ((vv.getD actor.toNat 0 + 1) &&& DOT_SEQ_MAX)

theorem pack_next_fields (actor : UInt32) (v : UInt64) (ha : actor < DOT_ACTOR_LIMIT)
    (hv : v < DOT_SEQ_MAX) :
    dotActor ((actor.toUInt64 <<< (48 : UInt64)) ||| ((v + 1) &&& DOT_SEQ_MAX)) = actor ∧
      dotSeq ((actor.toUInt64 <<< (48 : UInt64)) ||| ((v + 1) &&& DOT_SEQ_MAX)) = v + 1 := by
  unfold dotActor dotSeq DOT_SEQ_MAX DOT_ACTOR_LIMIT at *
  constructor <;> bv_decide (config := { timeout := 120 })

/-- The new dot is `(actor, vv[actor] + 1)`. -/
theorem nextDot_fields (vv : Array UInt64) (actor : UInt32) (ha : actor.toNat < 65536)
    (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX) :
    dotActor (nextDot vv actor) = actor ∧ dotSeq (nextDot vv actor) = vv.getD actor.toNat 0 + 1 ∧
      (dotSeq (nextDot vv actor)).toNat = (vv.getD actor.toNat 0).toNat + 1 := by
  obtain ⟨h1, h2⟩ := pack_next_fields actor (vv.getD actor.toNat 0)
    (by rw [UInt32.lt_iff_toNat_lt]; exact ha) hv
  refine ⟨h1, h2, ?_⟩
  rw [UInt64.lt_iff_toNat_lt, seq_max_toNat] at hv
  show (dotSeq ((actor.toUInt64 <<< (48 : UInt64)) ||| ((vv.getD actor.toNat 0 + 1) &&& DOT_SEQ_MAX))).toNat = _
  rw [h2, toNat_succ64 _ (by omega)]

/-- `dots_assign` refuses for want of room: nothing is removed and the
store is full, or the removed entries do not fit `dead`. -/
def AssignFull (entries dead : Array Dotted) (count lo hi : UInt32) (record : Bool) : Prop :=
  (lo.toNat = hi.toNat ∧ count.toNat = entries.size) ∨
    (record = true ∧ dead.size < hi.toNat - lo.toNat)

/-- **`dots_assign`, every outcome.** For a range `lo ≤ hi ≤ count` inside
the storage and span lengths below `2 ^ 32`:

* the actor is outside the vector or at or above `DOT_ACTOR_LIMIT`:
  `Err(.ActorOutOfRange)`;
* otherwise the actor's sequence number is exhausted: `Err(.Overflow)`;
* otherwise there is no room (`AssignFull`): `Err(.Full)`;

each with the entries, the vector and `dead` as they were. Otherwise `Ok`:
the delta carries the new entry `(key, nextDot vv actor)` and the new count
`count + 1 - (hi - lo)`; the live entries are the old ones below `lo`, the
new entry, and the old ones from `hi` on; the storage past them is as it
was; the actor's vector word is advanced by one; and with `record` the
first `hi - lo` entries of `dead` are the removed ones (the rest of `dead`
as it was), without it `dead` is unchanged. -/
theorem dots_assign_spec (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (key : UInt64) (lo hi : UInt32) (dead : Array Dotted) (record : Bool)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hd : dead.size < 2 ^ 32)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ count.toNat) (hcount : count.toNat ≤ entries.size)
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    (¬ (actor.toNat < vv.size ∧ actor.toNat < 65536) →
      dots_assign entries count vv actor key lo hi dead record fuel =
        some (.Err .ActorOutOfRange, entries, vv, dead)) ∧
    (actor.toNat < vv.size → actor.toNat < 65536 → DOT_SEQ_MAX ≤ vv.getD actor.toNat 0 →
      dots_assign entries count vv actor key lo hi dead record fuel =
        some (.Err .Overflow, entries, vv, dead)) ∧
    (actor.toNat < vv.size → actor.toNat < 65536 → vv.getD actor.toNat 0 < DOT_SEQ_MAX →
      AssignFull entries dead count lo hi record →
      dots_assign entries count vv actor key lo hi dead record fuel =
        some (.Err .Full, entries, vv, dead)) ∧
    (actor.toNat < vv.size → actor.toNat < 65536 → vv.getD actor.toNat 0 < DOT_SEQ_MAX →
      ¬ AssignFull entries dead count lo hi record →
      ∃ out out_dead,
        dots_assign entries count vv actor key lo hi dead record fuel =
          some (.Ok ⟨count + 1 - (hi - lo), ⟨key, nextDot vv actor⟩, true,
              if record then hi - lo else 0⟩,
            out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
        (count + 1 - (hi - lo)).toNat = count.toNat + 1 - (hi.toNat - lo.toNat) ∧
        (hi - lo).toNat = hi.toNat - lo.toNat ∧
        out.size = entries.size ∧
        out.toList.take (count.toNat + 1 - (hi.toNat - lo.toNat)) =
          entries.toList.take lo.toNat ++
            ⟨key, nextDot vv actor⟩ :: (entries.toList.drop hi.toNat).take (count.toNat - hi.toNat) ∧
        out.toList.drop (count.toNat + 1 - (hi.toNat - lo.toNat)) =
          entries.toList.drop (count.toNat + 1 - (hi.toNat - lo.toNat)) ∧
        out_dead.size = dead.size ∧
        (record = true →
          out_dead.toList.take (hi.toNat - lo.toNat) =
            (entries.toList.drop lo.toNat).take (hi.toNat - lo.toNat) ∧
          out_dead.toList.drop (hi.toNat - lo.toNat) = dead.toList.drop (hi.toNat - lo.toNat)) ∧
        (record = false → out_dead = dead)) := by
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hlo)
  have hlim : DOT_ACTOR_LIMIT.toNat = 65536 := rfl
  have hz : (0 : UInt32).toNat = 0 := rfl
  have hc1 : (decide (actor ≥ vv.size.toUInt32) || decide (actor ≥ DOT_ACTOR_LIMIT)) = true ↔
      ¬ (actor.toNat < vv.size ∧ actor.toNat < 65536) := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    show vv.size.toUInt32 ≤ actor ∨ DOT_ACTOR_LIMIT ≤ actor ↔ _
    rw [UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le, size_toUInt32 vv hv, hlim]; omega
  have hc2 : decide (vv.getD actor.toNat 0 ≥ DOT_SEQ_MAX) = true ↔
      DOT_SEQ_MAX ≤ vv.getD actor.toNat 0 := by
    rw [decide_eq_true_eq]
  have hr0 : (hi - lo == 0) = true ↔ lo.toNat = hi.toNat := by
    rw [beq_iff_eq]
    constructor
    · intro h; have := congrArg UInt32.toNat h; rw [hsub, hz] at this; omega
    · intro h; apply UInt32.toNat.inj; rw [hsub, hz]; omega
  have hc3 : (((hi - lo == 0) && (count == entries.size.toUInt32)) ||
      (record && decide (hi - lo > dead.size.toUInt32))) = true ↔
      AssignFull entries dead count lo hi record := by
    unfold AssignFull
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, hr0, beq_iff_eq, decide_eq_true_eq]
    show (_ ∧ count = entries.size.toUInt32) ∨ (record = true ∧ dead.size.toUInt32 < hi - lo) ↔ _
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 dead hd, hsub]
    have e2 : count = entries.size.toUInt32 ↔ count.toNat = entries.size := by
      constructor
      · intro h; rw [h, size_toUInt32 entries he]
      · intro h; apply UInt32.toNat.inj; rw [size_toUInt32 entries he]; exact h
    rw [e2]
  unfold dots_assign
  simp only [Option.bind_eq_bind, dot_pack, Option.pure_def, Option.bind_some]
  refine ⟨fun h => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 => ?_⟩
  · simp only [hc1.mpr h, ↓reduceIte, Option.bind_some]
  · have n1 := Bool.eq_false_iff.mpr (fun h => hc1.mp h ⟨h1, h2⟩)
    simp only [n1, Bool.false_eq_true, ↓reduceIte, hc2.mpr h3, Option.bind_some]
  · have n1 := Bool.eq_false_iff.mpr (fun h => hc1.mp h ⟨h1, h2⟩)
    have n2 := Bool.eq_false_iff.mpr (fun h => UInt64.not_le.mpr h3 (hc2.mp h))
    simp only [n1, n2, Bool.false_eq_true, ↓reduceIte, hc3.mpr h4, Option.bind_some]
  · have n1 := Bool.eq_false_iff.mpr (fun h => hc1.mp h ⟨h1, h2⟩)
    have n2 := Bool.eq_false_iff.mpr (fun h => UInt64.not_le.mpr h3 (hc2.mp h))
    have n3 := Bool.eq_false_iff.mpr (fun h => h4 (hc3.mp h))
    unfold AssignFull at h4
    obtain ⟨dead', i', hloop, hdsz, hdt, hdf⟩ := dead_loop_spec entries dead lo (hi - lo) record
      (by rw [hsub]; omega) he (by
        intro hr; rw [hsub]; apply Nat.le_of_not_lt; intro hlt; exact h4 (Or.inr ⟨hr, hlt⟩)) fuel (by rw [hsub]; omega)
    rw [hsub] at hdt
    have hcnt : (count + 1 - (hi - lo)).toNat = count.toNat + 1 - (hi.toNat - lo.toNat) := by
      rw [UInt32.toNat_sub, UInt32.toNat_add, hsub, show (1 : UInt32).toNat = 1 from rfl]
      have := count.toNat_lt
      omega
    simp only [n1, n2, n3, Bool.false_eq_true, ↓reduceIte, hloop, Option.bind_some]
    have hm : count.toNat + 1 - (hi.toNat - lo.toNat) = lo.toNat + 1 + (count.toNat - hi.toNat) := by
      omega
    by_cases hzr : lo.toNat = hi.toNat
    · have hroom : count.toNat < entries.size := by omega
      obtain ⟨o1, hshift, hosz, hread⟩ := dots_shift_up_spec entries lo count he (by omega) hroom fuel
        (by omega)
      simp only [hr0.mpr hzr, ↓reduceIte, hshift, Option.bind_some]
      refine ⟨_, dead', rfl, hcnt, hsub, by rw [Array.size_setIfInBounds, hosz], ?_, ?_, hdsz, hdt, hdf⟩
      · apply take_eq_insert entries _ default _ lo.toNat hi.toNat count.toNat _ hlo hhi hcount
          (by rw [Array.size_setIfInBounds, hosz]) hm (by omega)
        · intro p hp
          rw [getD_set, if_neg (by omega), hread, if_neg (by omega)]
        · rw [getD_set, if_pos ⟨rfl, by omega⟩]; rfl
        · intro p hp1 hp2
          rw [getD_set, if_neg (by omega), hread, if_pos (by omega)]
          congr 1; omega
      · apply drop_eq_of_getD entries _ default _ (by rw [Array.size_setIfInBounds, hosz])
        intro p hp
        rw [getD_set, if_neg (by omega), hread, if_neg (by omega)]
    · have hb : (hi - lo == 0) = false := Bool.eq_false_iff.mpr (fun h => hzr (hr0.mp h))
      have hgap : (hi - lo - 1).toNat = hi.toNat - lo.toNat - 1 := by
        rw [toNat_pred _ (by rw [hsub]; omega), hsub]
      obtain ⟨o1, hshift, hosz, hd1, hd2, hd3⟩ := dots_shift_down_spec entries hi count (hi - lo - 1) he
        (by rw [hgap]; omega) hhi hcount fuel hf
      rw [hgap] at hd1 hd2 hd3
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hshift, Option.bind_some]
      refine ⟨_, dead', rfl, hcnt, hsub, by rw [Array.size_setIfInBounds, hosz], ?_, ?_, hdsz, hdt, hdf⟩
      · apply take_eq_insert entries _ default _ lo.toNat hi.toNat count.toNat _ hlo hhi hcount
          (by rw [Array.size_setIfInBounds, hosz]) hm (by omega)
        · intro p hp
          rw [getD_set, if_neg (by omega), hd1 p (by omega)]
        · rw [getD_set, if_pos ⟨rfl, by omega⟩]; rfl
        · intro p hp1 hp2
          rw [getD_set, if_neg (by omega), hd2 p (by omega) (by omega)]
          congr 1; omega
      · apply drop_eq_of_getD entries _ default _ (by rw [Array.size_setIfInBounds, hosz])
        intro p hp
        rw [getD_set, if_neg (by omega), hd3 p (by omega)]

/-! ## `dots_assign` against the model -/

/-- The live state of a store: the first `count` entries, the vector, and a
cloud. The entry mutators neither read nor write the cloud, so it is any
list here. -/
abbrev liveOf (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (cl : List UInt64) :
    DotsState :=
  ⟨entries.toList.take count.toNat, vv, cl⟩

/-- The state `dots_assign` leaves, as a function of the one it started
from: the entries below `lo`, the new entry, the entries from `hi` on; the
actor's vector word advanced; the cloud as it was. -/
def assignState (s : DotsState) (lo hi : Nat) (actor : UInt32) (key : UInt64) : DotsState :=
  ⟨s.entries.take lo ++ ⟨key, nextDot s.vv actor⟩ :: s.entries.drop hi,
    s.vv.setIfInBounds actor.toNat (s.vv.getD actor.toNat 0 + 1), s.cloud⟩

/-- **Advancing the vector adds exactly the new dot to the context.** -/
theorem ctxHas_bump (vv : Array UInt64) (cl : List UInt64) (actor : UInt32)
    (ha : actor.toNat < vv.size) (ha' : actor.toNat < 65536)
    (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX) (w : UInt64) :
    ctxHas (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl w ↔
      ctxHas vv cl w ∨ w = nextDot vv actor := by
  obtain ⟨hA, _, hS⟩ := nextDot_fields vv actor ha' hv
  have hvn := hv
  rw [UInt64.lt_iff_toNat_lt, seq_max_toNat] at hvn
  have hs := toNat_succ64 (vv.getD actor.toNat 0) (by omega)
  unfold ctxHas
  rw [Array.size_setIfInBounds, getD_set]
  by_cases hw : actor.toNat = (dotActor w).toNat
  · rw [if_pos ⟨hw, ha⟩]
    have hw' : dotActor w = actor := UInt32.toNat.inj hw.symm
    rw [← hw]
    simp only [UInt64.le_iff_toNat_le, hs]
    constructor
    · rintro (⟨_, h⟩ | h)
      · by_cases he : (dotSeq w).toNat = (vv.getD actor.toNat 0).toNat + 1
        · exact Or.inr (dot_inj w _ (by rw [hw', hA]) (UInt64.toNat.inj (by rw [he, hS])))
        · exact Or.inl (Or.inl ⟨ha, by omega⟩)
      · exact Or.inl (Or.inr h)
    · rintro ((⟨_, h⟩ | h) | h)
      · exact Or.inl ⟨ha, by omega⟩
      · exact Or.inr h
      · exact Or.inl ⟨ha, by rw [h, hS]; omega⟩
  · rw [if_neg (fun h => hw h.1)]
    have hne : w ≠ nextDot vv actor := fun h => hw (by rw [h, hA])
    simp only [hne, or_false]

/-- **The new dot is new.** In a valid state the context does not hold the
dot `dots_assign` mints: the vector does not cover it, and a compact cloud
holds no dot adjacent to the vector. -/
theorem nextDot_fresh (s : DotsState) (val : DotsValid s) (actor : UInt32)
    (hv : s.vv.getD actor.toNat 0 < DOT_SEQ_MAX) (ha : actor.toNat < s.vv.size) :
    ¬ (dotsOf s).ctx (dotOf (nextDot s.vv actor)) := by
  obtain ⟨hA, _, hS⟩ := nextDot_fields s.vv actor (by have := val.actors; omega) hv
  rw [dotsOf_ctx]
  rintro (⟨_, h⟩ | h)
  · rw [hA, UInt64.le_iff_toNat_le, hS] at h; omega
  · have := (val.compact _ h).2
    rw [hA, hS] at this; omega

/-- **`dots_assign` keeps a checked state checked**, when the new entry
sorts between the entries it is placed between (the callers' guarantee) and
the cloud does not hold the dot after the new one: that dot would be
adjacent to the advanced vector (`dots_assign_not_compact`). -/
theorem assignState_checked (s : DotsState) (lo hi : Nat) (actor : UInt32) (key : UInt64)
    (c : DotsChecked s) (ha : actor.toNat < s.vv.size)
    (hv : s.vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hbelow : ∀ e, e ∈ s.entries.take lo → dottedLess e ⟨key, nextDot s.vv actor⟩ = true)
    (habove : ∀ e, e ∈ s.entries.drop hi → dottedLess ⟨key, nextDot s.vv actor⟩ e = true)
    (hcloud : ∀ d, d ∈ s.cloud → dotActor d = actor →
      (dotSeq d).toNat ≠ (s.vv.getD actor.toNat 0).toNat + 2) :
    DotsChecked (assignState s lo hi actor key) := by
  obtain ⟨val, obs⟩ := c
  have ha' : actor.toNat < 65536 := by have := val.actors; omega
  obtain ⟨hA, _, hS⟩ := nextDot_fields s.vv actor ha' hv
  have hvn := hv
  rw [UInt64.lt_iff_toNat_lt, seq_max_toNat] at hvn
  have hs := toNat_succ64 (s.vv.getD actor.toNat 0) (by omega)
  have hget : ∀ k, ((s.vv.setIfInBounds actor.toNat (s.vv.getD actor.toNat 0 + 1)).getD k 0).toNat =
      if k = actor.toNat then (s.vv.getD actor.toNat 0).toNat + 1 else (s.vv.getD k 0).toNat := by
    intro k
    rw [getD_set]
    by_cases hk : actor.toNat = k
    · rw [if_pos ⟨hk, ha⟩, if_pos hk.symm, hs]
    · rw [if_neg (fun h => hk h.1), if_neg (fun h => hk h.symm)]
  refine ⟨⟨?_, val.cloud_sorted, ?_, ?_, ?_⟩, ?_⟩
  · simp only [assignState, EntriesSorted]
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.sublist (List.take_sublist _ _) val.entries_sorted,
      List.pairwise_cons.mpr ⟨habove,
        List.Pairwise.sublist (List.drop_sublist _ _) val.entries_sorted⟩, ?_⟩
    intro a hain b hb
    rcases List.mem_cons.mp hb with h | h
    · rw [h]; exact hbelow a hain
    · exact dottedLess_trans _ _ _ (hbelow a hain) (habove b h)
  · simp only [assignState, Array.size_setIfInBounds]
    exact val.actors
  · intro k hk
    have hk' : k < s.vv.size := by simpa only [assignState, Array.size_setIfInBounds] using hk
    have := val.seqs k hk'
    rw [UInt64.le_iff_toNat_le, seq_max_toNat] at this ⊢
    show ((s.vv.setIfInBounds actor.toNat (s.vv.getD actor.toNat 0 + 1)).getD k 0).toNat ≤ _
    rw [hget]
    by_cases hka : k = actor.toNat
    · rw [if_pos hka]; omega
    · rw [if_neg hka]; exact this
  · simp only [assignState, Array.size_setIfInBounds]
    intro d hd
    have := val.compact d hd
    refine ⟨this.1, ?_⟩
    rw [hget]
    by_cases hk : (dotActor d).toNat = actor.toNat
    · rw [if_pos hk]
      have h1 := hcloud d hd (UInt32.toNat.inj hk)
      have h2 := this.2
      rw [hk] at h2
      omega
    · rw [if_neg hk]; exact this.2
  · intro e he
    simp only [assignState] at he ⊢
    rw [Array.size_setIfInBounds, ctxHas_bump s.vv s.cloud actor ha ha' hv]
    rcases List.mem_append.mp he with h | h
    · have := obs e (List.mem_of_mem_take h)
      exact ⟨this.1, this.2.1, Or.inl this.2.2⟩
    · rcases List.mem_cons.mp h with h | h
      · rw [h]
        refine ⟨fun h0 => ?_, by rw [hA]; exact ha, Or.inr rfl⟩
        have := congrArg UInt64.toNat h0
        rw [hS] at this
        have hz : (0 : UInt64).toNat = 0 := rfl
        omega
      · have := obs e (List.mem_of_mem_drop h)
        exact ⟨this.1, this.2.1, Or.inl this.2.2⟩

/-- **`dots_assign` is the model's `assign`.** When the replaced range
`[lo, hi)` holds exactly the entries whose key satisfies `drop`, the state
`dots_assign` leaves denotes `DotStore.assign` of the state it started
from, under the new dot. -/
theorem assignState_refines (s : DotsState) (lo hi : Nat) (actor : UInt32) (key : UInt64)
    (drop : UInt64 → Prop) (ha : actor.toNat < s.vv.size) (ha' : actor.toNat < 65536)
    (hv : s.vv.getD actor.toNat 0 < DOT_SEQ_MAX) (hlo : lo ≤ hi)
    (hkeep₁ : ∀ e, e ∈ s.entries.take lo → ¬ drop e.key)
    (hdrop : ∀ e, e ∈ (s.entries.drop lo).take (hi - lo) → drop e.key)
    (hkeep₂ : ∀ e, e ∈ s.entries.drop hi → ¬ drop e.key) :
    dotsOf (assignState s lo hi actor key) =
      DotStore.assign (dotsOf s) drop key (dotOf (nextDot s.vv actor)) := by
  apply DotStore.ext
  · intro e
    simp only [dotsOf, DotStore.assign, assignState]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases List.mem_append.mp hx with h | h
      · exact Or.inr ⟨⟨x, List.mem_of_mem_take h, rfl⟩, hkeep₁ x h⟩
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr ⟨⟨x, List.mem_of_mem_drop h, rfl⟩, hkeep₂ x h⟩
    · rintro (h | ⟨⟨x, hx, rfl⟩, hnd⟩)
      · exact ⟨⟨key, nextDot s.vv actor⟩, List.mem_append_right _ List.mem_cons_self, h.symm⟩
      · rcases mem_three s.entries lo hi hlo x hx with h | h | h
        · exact ⟨x, List.mem_append_left _ h, rfl⟩
        · exact absurd (hdrop x h) hnd
        · exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ h), rfl⟩
  · intro d
    simp only [dotsOf, DotStore.assign, assignState]
    constructor
    · rintro ⟨w, rfl, hw⟩
      rcases (ctxHas_bump s.vv s.cloud actor ha ha' hv w).mp hw with h | h
      · exact Or.inr ⟨w, rfl, h⟩
      · exact Or.inl (by rw [h])
    · rintro (h | ⟨w, rfl, hw⟩)
      · exact ⟨nextDot s.vv actor, h.symm, (ctxHas_bump s.vv s.cloud actor ha ha' hv _).mpr (Or.inr rfl)⟩
      · exact ⟨w, rfl, (ctxHas_bump s.vv s.cloud actor ha ha' hv w).mpr (Or.inl hw)⟩

/-- The live prefix `dots_assign` leaves is `assignState` of the live
prefix it started from. -/
theorem assign_live_eq (l : List Dotted) (x : Dotted) (lo hi n : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    l.take lo ++ x :: (l.drop hi).take (n - hi) = (l.take n).take lo ++ x :: (l.take n).drop hi := by
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]

/-- **`dots_assign` refines the model.** For a state `dots_valid` accepts
(`DotsChecked`), an actor of the vector whose sequence number is not
exhausted, room for the result, a new entry that sorts between the entries
below `lo` and those from `hi` on (the callers' guarantee), a range
`[lo, hi)` that holds exactly the live entries whose key satisfies `drop`,
and a cloud without a dot of `actor`: `dots_assign` returns `Ok`; the live
state it leaves is `assignState` of the one it started from, is accepted by
`dots_valid` again, and denotes `DotStore.assign` under the new dot; and
that dot was not in the context before. -/
theorem dots_assign_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (key : UInt64) (lo hi : UInt32) (dead : Array Dotted)
    (record : Bool) (drop : UInt64 → Prop)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ count.toNat) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hroom : ¬ AssignFull entries dead count lo hi record)
    (hbelow : ∀ e, e ∈ (liveOf entries count vv cl).entries.take lo.toNat →
      dottedLess e ⟨key, nextDot vv actor⟩ = true)
    (habove : ∀ e, e ∈ (liveOf entries count vv cl).entries.drop hi.toNat →
      dottedLess ⟨key, nextDot vv actor⟩ e = true)
    (hkeep₁ : ∀ e, e ∈ (liveOf entries count vv cl).entries.take lo.toNat → ¬ drop e.key)
    (hdrop : ∀ e, e ∈ ((liveOf entries count vv cl).entries.drop lo.toNat).take (hi.toNat - lo.toNat) →
      drop e.key)
    (hkeep₂ : ∀ e, e ∈ (liveOf entries count vv cl).entries.drop hi.toNat → ¬ drop e.key)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor)
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ out out_dead,
      dots_assign entries count vv actor key lo hi dead record fuel =
        some (.Ok ⟨count + 1 - (hi - lo), ⟨key, nextDot vv actor⟩, true,
            if record then hi - lo else 0⟩,
          out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
      out.size = entries.size ∧ out_dead.size = dead.size ∧
      liveOf out (count + 1 - (hi - lo)) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
        assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key ∧
      DotsChecked (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key) ∧
      dotsOf (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key) =
        DotStore.assign (dotsOf (liveOf entries count vv cl)) drop key (dotOf (nextDot vv actor)) ∧
      ¬ (dotsOf (liveOf entries count vv cl)).ctx (dotOf (nextDot vv actor)) := by
  have hact : actor.toNat < 65536 := by have := c.1.actors; exact Nat.lt_of_lt_of_le ha this
  obtain ⟨out, out_dead, heq, hcnt, _, hosz, htake, _, hdsz, _, _⟩ :=
    (dots_assign_spec entries count vv actor key lo hi dead record he
      (Nat.lt_of_le_of_lt c.1.actors (by omega)) hd hlo hhi hcount fuel hf).2.2.2 ha hact hv hroom
  refine ⟨out, out_dead, heq, hosz, hdsz, ?_,
    assignState_checked _ _ _ actor key c ha hv hbelow habove
      (fun d hd' ha' => absurd ha' (hcloud d hd')),
    assignState_refines _ _ _ actor key drop ha hact hv hlo hkeep₁ hdrop hkeep₂,
    nextDot_fresh _ c.1 actor hv ha⟩
  simp only [liveOf, assignState, hcnt, htake]
  rw [assign_live_eq _ _ _ _ _ hlo hhi]

/-! ## `dots_clear` -/

/-- The recording loop of `dots_clear` is the one of `dots_assign`. -/
theorem clear_loop_eq (entries : Array Dotted) (lo : UInt32) (record : Bool) (removed : UInt32)
    (fuel : Nat) : ∀ (dead : Array Dotted) (i : UInt32),
    dots_clear.loop1 entries lo dead record removed i fuel =
      dots_assign.loop1 entries lo dead record removed i fuel := by
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro dead i
    unfold dots_clear.loop1 dots_assign.loop1
    simp only [ih]

/-- **`dots_clear`, every outcome.** For a range `lo ≤ hi ≤ count` inside
the storage and span lengths below `2 ^ 32`: with `record` and a `dead`
shorter than the range, `Err(.Full)` with the entries and `dead` as they
were. Otherwise `Ok`: the delta has no live entry and the new count
`count - (hi - lo)`; the live entries are the old ones below `lo` and from
`hi` on; the storage past them is as it was; and with `record` the first
`hi - lo` entries of `dead` are the removed ones (the rest of `dead` as it
was), without it `dead` is unchanged. -/
theorem dots_clear_spec (entries : Array Dotted) (count lo hi : UInt32) (dead : Array Dotted)
    (record : Bool) (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ count.toNat) (hcount : count.toNat ≤ entries.size)
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    (record = true ∧ dead.size < hi.toNat - lo.toNat →
      dots_clear entries count lo hi dead record fuel = some (.Err .Full, entries, dead)) ∧
    (¬ (record = true ∧ dead.size < hi.toNat - lo.toNat) →
      ∃ out out_dead,
        dots_clear entries count lo hi dead record fuel =
          some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, if record then hi - lo else 0⟩,
            out, out_dead) ∧
        (count - (hi - lo)).toNat = count.toNat - (hi.toNat - lo.toNat) ∧
        (hi - lo).toNat = hi.toNat - lo.toNat ∧
        out.size = entries.size ∧
        out.toList.take (count.toNat - (hi.toNat - lo.toNat)) =
          entries.toList.take lo.toNat ++ (entries.toList.drop hi.toNat).take (count.toNat - hi.toNat) ∧
        out.toList.drop (count.toNat - (hi.toNat - lo.toNat)) =
          entries.toList.drop (count.toNat - (hi.toNat - lo.toNat)) ∧
        out_dead.size = dead.size ∧
        (record = true →
          out_dead.toList.take (hi.toNat - lo.toNat) =
            (entries.toList.drop lo.toNat).take (hi.toNat - lo.toNat) ∧
          out_dead.toList.drop (hi.toNat - lo.toNat) = dead.toList.drop (hi.toNat - lo.toNat)) ∧
        (record = false → out_dead = dead)) := by
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hlo)
  have hc : (record && decide (hi - lo > dead.size.toUInt32)) = true ↔
      (record = true ∧ dead.size < hi.toNat - lo.toNat) := by
    rw [Bool.and_eq_true, decide_eq_true_eq]
    show (record = true ∧ dead.size.toUInt32 < hi - lo) ↔ _
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 dead hd, hsub]
  unfold dots_clear
  simp only [Option.bind_eq_bind, Option.pure_def, clear_loop_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [hc.mpr h, ↓reduceIte, Option.bind_some]
  · have n1 := Bool.eq_false_iff.mpr (fun h' => h (hc.mp h'))
    obtain ⟨dead', i', hloop, hdsz, hdt, hdf⟩ := dead_loop_spec entries dead lo (hi - lo) record
      (by rw [hsub]; omega) he (by
        intro hr; rw [hsub]; apply Nat.le_of_not_lt; intro hlt; exact h ⟨hr, hlt⟩)
      fuel (by rw [hsub]; omega)
    rw [hsub] at hdt
    have hcnt : (count - (hi - lo)).toNat = count.toNat - (hi.toNat - lo.toNat) := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hsub]; omega), hsub]
    obtain ⟨o1, hshift, hosz, hd1, hd2, hd3⟩ := dots_shift_down_spec entries hi count (hi - lo) he
      (by rw [hsub]; omega) hhi hcount fuel hf
    rw [hsub] at hd1 hd2 hd3
    simp only [n1, Bool.false_eq_true, ↓reduceIte, hloop, Option.bind_some, hshift]
    refine ⟨o1, dead', rfl, hcnt, hsub, hosz, ?_, ?_, hdsz, hdt, hdf⟩
    · exact take_eq_remove entries o1 default lo.toNat hi.toNat count.toNat hlo hhi hcount hosz
        (fun p hp => hd1 p (by omega)) (fun p hp1 hp2 => hd2 p (by omega) hp2)
    · exact drop_eq_of_getD entries o1 default _ hosz hd3

/-! ## `dots_clear` against the model -/

/-- The state `dots_clear` leaves: the entries below `lo` and from `hi`
on; the context as it was. -/
def clearState (s : DotsState) (lo hi : Nat) : DotsState :=
  ⟨s.entries.take lo ++ s.entries.drop hi, s.vv, s.cloud⟩

theorem clear_sublist {α : Type} (l : List α) (lo hi : Nat) (hlo : lo ≤ hi) :
    (l.take lo ++ l.drop hi).Sublist l := by
  have h := List.Sublist.append (List.Sublist.refl (l.take lo)) (List.drop_sublist_drop_left l hlo)
  rwa [List.take_append_drop] at h

/-- **`dots_clear` keeps a checked state checked.** -/
theorem clearState_checked (s : DotsState) (lo hi : Nat) (c : DotsChecked s) (hlo : lo ≤ hi) :
    DotsChecked (clearState s lo hi) :=
  ⟨⟨List.Pairwise.sublist (clear_sublist s.entries lo hi hlo) c.1.entries_sorted, c.1.cloud_sorted,
      c.1.actors, c.1.seqs, c.1.compact⟩,
    fun e he => c.2 e ((clear_sublist s.entries lo hi hlo).subset he)⟩

/-- **`dots_clear` is the model's `clear`.** When the removed range
`[lo, hi)` holds exactly the entries whose key satisfies `drop`, the state
`dots_clear` leaves denotes `DotStore.clear` of the state it started
from. -/
theorem clearState_refines (s : DotsState) (lo hi : Nat) (drop : UInt64 → Prop) (hlo : lo ≤ hi)
    (hkeep₁ : ∀ e, e ∈ s.entries.take lo → ¬ drop e.key)
    (hdrop : ∀ e, e ∈ (s.entries.drop lo).take (hi - lo) → drop e.key)
    (hkeep₂ : ∀ e, e ∈ s.entries.drop hi → ¬ drop e.key) :
    dotsOf (clearState s lo hi) = DotStore.clear (dotsOf s) drop := by
  apply DotStore.ext
  · intro e
    simp only [dotsOf, DotStore.clear, clearState]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases List.mem_append.mp hx with h | h
      · exact ⟨⟨x, List.mem_of_mem_take h, rfl⟩, hkeep₁ x h⟩
      · exact ⟨⟨x, List.mem_of_mem_drop h, rfl⟩, hkeep₂ x h⟩
    · rintro ⟨⟨x, hx, rfl⟩, hnd⟩
      rcases mem_three s.entries lo hi hlo x hx with h | h | h
      · exact ⟨x, List.mem_append_left _ h, rfl⟩
      · exact absurd (hdrop x h) hnd
      · exact ⟨x, List.mem_append_right _ h, rfl⟩
  · intro d
    rfl

theorem clear_live_eq (l : List Dotted) (lo hi n : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    l.take lo ++ (l.drop hi).take (n - hi) = (l.take n).take lo ++ (l.take n).drop hi := by
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]

/-- **`dots_clear` refines the model.** For a state `dots_valid` accepts
(`DotsChecked`), room in `dead` when recording, and a range `[lo, hi)` that
holds exactly the live entries whose key satisfies `drop`: `dots_clear`
returns `Ok`; the live state it leaves is `clearState` of the one it
started from, is accepted by `dots_valid` again, and denotes
`DotStore.clear`. The vector and the cloud are not passed to `dots_clear`
and so are unchanged. -/
theorem dots_clear_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (lo hi : UInt32) (dead : Array Dotted) (record : Bool) (drop : UInt64 → Prop)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ count.toNat) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (hroom : ¬ (record = true ∧ dead.size < hi.toNat - lo.toNat))
    (hkeep₁ : ∀ e, e ∈ (liveOf entries count vv cl).entries.take lo.toNat → ¬ drop e.key)
    (hdrop : ∀ e, e ∈ ((liveOf entries count vv cl).entries.drop lo.toNat).take (hi.toNat - lo.toNat) →
      drop e.key)
    (hkeep₂ : ∀ e, e ∈ (liveOf entries count vv cl).entries.drop hi.toNat → ¬ drop e.key)
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ out out_dead,
      dots_clear entries count lo hi dead record fuel =
        some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, if record then hi - lo else 0⟩, out, out_dead) ∧
      out.size = entries.size ∧ out_dead.size = dead.size ∧
      liveOf out (count - (hi - lo)) vv cl = clearState (liveOf entries count vv cl) lo.toNat hi.toNat ∧
      DotsChecked (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) ∧
      dotsOf (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) =
        DotStore.clear (dotsOf (liveOf entries count vv cl)) drop := by
  obtain ⟨out, out_dead, heq, hcnt, _, hosz, htake, _, hdsz, _, _⟩ :=
    (dots_clear_spec entries count lo hi dead record he hd hlo hhi hcount fuel hf).2 hroom
  refine ⟨out, out_dead, heq, hosz, hdsz, ?_, clearState_checked _ _ _ c hlo,
    clearState_refines _ _ _ drop hlo hkeep₁ hdrop hkeep₂⟩
  simp only [liveOf, clearState, hcnt, htake]
  rw [clear_live_eq _ _ _ _ hlo hhi]

/-! ## Searches of `dots_apply_delta` -/

/-- **`ctx_contains_span` decides `ctxHas`** on the live cloud, and returns
the vector and the cloud as they were. -/
theorem ctx_contains_span_spec (vv cloud : Array UInt64) (count : UInt32) (hv : vv.size < 2 ^ 32)
    (hc : cloud.size < 2 ^ 32) (hcount : count.toNat ≤ cloud.size)
    (hs : (cloud.toList.take count.toNat).Pairwise (· < ·)) (w : UInt64) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ctx_contains_span vv cloud count w fuel =
      some (decide (ctxHas vv (cloud.toList.take count.toNat) w), vv, cloud) := by
  unfold ctx_contains_span
  simp only [dot_actor_eq, dot_seq_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hcov : (dotActor w).toNat < vv.size ∧ dotSeq w ≤ vv.getD (dotActor w).toNat 0
  · have hb : (decide (dotActor w < vv.size.toUInt32) &&
        decide (dotSeq w ≤ vv.getD (dotActor w).toNat 0)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, lt_size_iff vv hv]; exact hcov
    simp only [hb, ↓reduceIte, Option.bind_some]
    exact congrArg (fun b => some (b, vv, cloud)) (decide_eq_true (Or.inl hcov)).symm
  · have hb : (decide (dotActor w < vv.size.toUInt32) &&
        decide (dotSeq w ≤ vv.getD (dotActor w).toNat 0)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, lt_size_iff vv hv] at h
      exact hcov h
    obtain ⟨at_, hlow, hat, hbelow, habove⟩ := gset_lower_span_spec cloud count hcount hc hs w fuel hf
    have hfound := lower_found cloud count at_ w hcount
      (take_pairwise_getD (· < ·) cloud 0 count.toNat hcount hs) hbelow habove
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hlow, Option.bind_some]
    have : (decide (at_ < count) && (cloud.getD at_.toNat 0 == w)) =
        decide (ctxHas vv (cloud.toList.take count.toNat) w) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq,
        UInt32.lt_iff_toNat_lt, ← hfound]
      exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' hcov) id⟩
    rw [this]

/-- The binary search of `dots_seek` over a sorted prefix of length `n`. -/
theorem dots_seek_loop (entries : Array Dotted) (n : Nat) (hsz : entries.size < 2 ^ 32)
    (hn : n ≤ entries.size)
    (hs : ∀ p q, p < q → q < n →
      dottedLess (entries.getD p default) (entries.getD q default) = true)
    (entry : Dotted) (fuel : Nat) :
    ∀ (lo hi : UInt32), lo.toNat ≤ hi.toNat → hi.toNat ≤ n →
    (∀ p, p < lo.toNat → dottedLess (entries.getD p default) entry = true) →
    (∀ p, hi.toNat ≤ p → p < n → ¬ dottedLess (entries.getD p default) entry = true) →
    hi.toNat - lo.toNat < fuel →
    ∃ lo' hi', dots_seek.loop1 entries entry lo hi fuel = some (lo', hi') ∧ lo'.toNat ≤ n ∧
      (∀ p, p < lo'.toNat → dottedLess (entries.getD p default) entry = true) ∧
      (∀ p, lo'.toNat ≤ p → p < n → ¬ dottedLess (entries.getD p default) entry = true) := by
  induction fuel with
  | zero => intro lo hi _ _ _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hle hhi hbelow habove hf
    unfold dots_seek.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hc : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte, dotted_less_eq, Option.bind_eq_bind, Option.bind_some]
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub, show (2 : UInt32).toNat = 2 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hm1 : lo.toNat ≤ (lo + (hi - lo) / 2).toNat := by omega
      have hm2 : (lo + (hi - lo) / 2).toNat < hi.toNat := by omega
      by_cases hk : dottedLess (entries.getD (lo + (hi - lo) / 2).toNat default) entry = true
      · simp only [hk, ↓reduceIte, Option.pure_def, Option.bind_some]
        have hs1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
        refine ih _ _ (by omega) hhi ?_ habove (by omega)
        intro p hp
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact dottedLess_trans _ _ _ (hs p _ (by omega) (by omega)) hk
      · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
          Option.bind_some]
        refine ih _ _ hm1 (by omega) hbelow ?_ (by omega)
        intro p hp hps
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact fun h => hk (dottedLess_trans _ _ _ (hs _ p (by omega) hps) h)
    · have hc : decide (lo < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lo, hi, rfl, by omega, hbelow, ?_⟩
      intro p hp hps
      exact habove p (by omega) hps

/-- **`dots_seek` finds the first live entry not below `entry`.** -/
theorem dots_seek_spec (entries : Array Dotted) (count : UInt32) (hsz : entries.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hv : EntriesSorted (entries.toList.take count.toNat))
    (entry : Dotted) (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ at_, dots_seek entries count entry fuel = some (at_, entries) ∧ at_.toNat ≤ count.toNat ∧
      (∀ p, p < at_.toNat → dottedLess (entries.getD p default) entry = true) ∧
      (∀ p, at_.toNat ≤ p → p < count.toNat →
        ¬ dottedLess (entries.getD p default) entry = true) := by
  obtain ⟨lo', hi', heq, h1, h2, h3⟩ := dots_seek_loop entries count.toNat hsz hcount
    (take_pairwise_getD _ entries default count.toNat hcount hv) entry fuel 0 count (by simp)
    (Nat.le_refl _) (by simp) (by intro p hp hps; omega) (by simpa using hf)
  refine ⟨lo', ?_, h1, h2, h3⟩
  unfold dots_seek
  simp only [Option.bind_eq_bind, heq, Option.bind_some]
  rfl

/-- **`dots_find` finds the live index of exactly `entry`**, or returns
`count`. -/
theorem dots_find_spec (entries : Array Dotted) (count : UInt32) (hsz : entries.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hv : EntriesSorted (entries.toList.take count.toNat))
    (entry : Dotted) (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ at_, dots_find entries count entry fuel = some (at_, entries) ∧ at_.toNat ≤ count.toNat ∧
      (at_.toNat < count.toNat ↔ entry ∈ entries.toList.take count.toNat) ∧
      (at_.toNat < count.toNat → entries.getD at_.toNat default = entry) := by
  obtain ⟨a, heq, ha, hbelow, habove⟩ := dots_seek_spec entries count hsz hcount hv entry fuel hf
  have hsorted := take_pairwise_getD _ entries default count.toNat hcount hv
  have hmem := mem_take_iff entries default count.toNat hcount entry
  unfold dots_find
  simp only [Option.bind_eq_bind, heq, Option.bind_some, Option.pure_def]
  by_cases hc : a.toNat < count.toNat ∧ entries.getD a.toNat default = entry
  · have hb : ((decide (a < count) && ((entries.getD a.toNat default).key == entry.key)) &&
        ((entries.getD a.toNat default).dot == entry.dot)) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq,
        UInt32.lt_iff_toNat_lt, hc.2]
      exact ⟨⟨hc.1, rfl⟩, rfl⟩
    simp only [hb, ↓reduceIte]
    exact ⟨a, rfl, ha, ⟨fun _ => hmem.mpr ⟨a.toNat, hc.1, hc.2⟩, fun _ => hc.1⟩, fun _ => hc.2⟩
  · have hb : ((decide (a < count) && ((entries.getD a.toNat default).key == entry.key)) &&
        ((entries.getD a.toNat default).dot == entry.dot)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq,
        UInt32.lt_iff_toNat_lt] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      apply hc
      refine ⟨h1, ?_⟩
      cases hx : entries.getD a.toNat default
      cases entry
      rw [hx] at h2 h3
      simp only [Dotted.mk.injEq]
      exact ⟨h2, h3⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨count, rfl, Nat.le_refl _, ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => ?_⟩,
      fun h => absurd h (Nat.lt_irrefl _)⟩
    exfalso
    obtain ⟨p, hp, hpe⟩ := hmem.mp h
    by_cases h1 : p < a.toNat
    · have := hbelow p h1
      rw [hpe] at this
      exact dottedLess_irrefl _ this
    · by_cases h2 : p = a.toNat
      · exact hc ⟨by omega, h2 ▸ hpe⟩
      · have h3 := hsorted a.toNat p (by omega) hp
        rw [hpe] at h3
        exact habove a.toNat (Nat.le_refl _) (by omega) h3

/-! ## `ctx_add` with room only when it is needed -/

/-- The dot takes a new cloud word: the context does not hold it and it
does not directly extend the vector. This is the condition under which
`dots_apply_delta` counts a dot against the cloud's free space. -/
def NeedsRoom (vv : Array UInt64) (cl : List UInt64) (d : UInt64) : Prop :=
  ¬ ctxHas vv cl d ∧ ¬ dotSeq d - vv.getD (dotActor d).toNat 0 = 1

instance (vv : Array UInt64) (cl : List UInt64) (d : UInt64) : Decidable (NeedsRoom vv cl d) := by
  unfold NeedsRoom; infer_instance

/-- **`ctx_add` needs room only for a dot that takes a new cloud word.**
`ctx_add_spec` with its hypothesis `count < cloud.size` weakened to
`count ≤ cloud.size` and room when `NeedsRoom` holds: the same result, and
the count does not grow unless `NeedsRoom` holds. (The proof is that of
`ctx_add_spec`; only the path that inserts uses the room.) -/
theorem ctx_add_room (vv cloud : Array UInt64) (count : UInt32) (dot : UInt64)
    (hv : vv.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32) (hcount : count.toNat ≤ cloud.size)
    (val : CtxValid vv (cloud.toList.take count.toNat)) (hact : (dotActor dot).toNat < vv.size)
    (hroom : NeedsRoom vv (cloud.toList.take count.toNat) dot → count.toNat < cloud.size)
    (fuel : Nat) (hf : count.toNat + 2 < fuel) :
    ∃ count' cloud', ctx_add vv cloud count dot fuel =
        some (count', (compactL vv (gsetUnion (cloud.toList.take count.toNat) [dot])).1, cloud') ∧
      cloud'.size = cloud.size ∧ count'.toNat ≤ count.toNat + 1 ∧
      (¬ NeedsRoom vv (cloud.toList.take count.toNat) dot → count'.toNat ≤ count.toNat) ∧
      cloud'.toList.take count'.toNat =
        (compactL vv (gsetUnion (cloud.toList.take count.toNat) [dot])).2 := by
  obtain ⟨at_, hlow, hat, hbelow, habove⟩ :=
    gset_lower_span_spec cloud count hcount hc val.cloud_sorted dot fuel (by omega)
  have hsorted := take_pairwise_getD (· < ·) cloud 0 count.toNat hcount val.cloud_sorted
  have hfound := lower_found cloud count at_ dot hcount hsorted hbelow habove
  have hmemp := mem_take_iff cloud 0 count.toNat hcount
  have hsplit := take_split cloud.toList at_.toNat count.toNat hat
  have hkept : ∀ d, d ∈ cloud.toList.take count.toNat → Kept vv d :=
    fun d hd => kept_of_gap vv d (val.compact d hd).2
  have hA : ∀ x, x ∈ cloud.toList.take at_.toNat → x < dot := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := (mem_take_iff cloud 0 at_.toNat (by omega) x).mp hx
    exact hbelow p hp
  have hB : ¬ dot ∈ cloud.toList.take count.toNat →
      ∀ x, x ∈ (cloud.toList.drop at_.toNat).take (count.toNat - at_.toNat) → dot < x := by
    intro hnot x hx
    obtain ⟨p, hp1, hp2, rfl⟩ := (mem_slice_iff cloud 0 at_.toNat count.toNat hcount x).mp hx
    have hle := habove p hp1 hp2
    rw [UInt64.lt_iff_toNat_lt]
    rw [UInt64.le_iff_toNat_le] at hle
    have hne : (cloud.getD p 0).toNat ≠ dot.toNat :=
      fun h => hnot ((hmemp dot).mpr ⟨p, hp2, UInt64.toNat.inj h⟩)
    omega
  have hU : ¬ dot ∈ cloud.toList.take count.toNat →
      gsetUnion (cloud.toList.take count.toNat) [dot] =
        cloud.toList.take at_.toNat ++
          dot :: (cloud.toList.drop at_.toNat).take (count.toNat - at_.toNat) := by
    intro hnot
    rw [hsplit, gsetUnion_insert dot _ _ hA (hB hnot)]
  have hkA : ∀ d, d ∈ cloud.toList.take at_.toNat → Kept vv d := by
    intro d hd; apply hkept; rw [hsplit]; exact List.mem_append_left _ hd
  unfold ctx_add
  simp only [dot_actor_eq, dot_seq_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hcov : dotSeq dot ≤ vv.getD (dotActor dot).toNat 0
  · -- Already covered by the vector.
    have hnot : ¬ dot ∈ cloud.toList.take count.toNat := by
      intro hin
      have := (val.compact dot hin).2
      rw [UInt64.le_iff_toNat_le] at hcov; omega
    have hres : compactL vv (gsetUnion (cloud.toList.take count.toNat) [dot]) =
        (vv, cloud.toList.take count.toNat) := by
      rw [hU hnot, compactL_append_kept _ _ _ hkA, compactL, if_pos hact, if_pos hcov,
        compactL_all_kept _ _ (fun d hd => hkept d (by rw [hsplit]; exact List.mem_append_right _ hd)),
        ← hsplit]
    simp only [decide_eq_true hcov, ↓reduceIte, Option.bind_some, hres]
    exact ⟨count, cloud, rfl, rfl, by omega, fun _ => Nat.le_refl _, rfl⟩
  · simp only [decide_eq_false hcov, Bool.false_eq_true, ↓reduceIte, hlow, Option.bind_some]
    by_cases hext : dotSeq dot - vv.getD (dotActor dot).toNat 0 = 1
    · -- The dot extends the vector: absorb what follows it.
      have hextn := (extends_iff _ _ hcov).mp hext
      have hnot : ¬ dot ∈ cloud.toList.take count.toNat := by
        intro hin
        have := (val.compact dot hin).2
        omega
      have hb : (dotSeq dot - vv.getD (dotActor dot).toNat 0 == 1) = true := beq_iff_eq.mpr hext
      obtain ⟨vv', end', more', hloop, he1, he2, hvsz, hother, hmax', hcomp, hstop⟩ :=
        ctx_absorb_loop cloud count (dotActor dot) hcount fuel
          (vv.setIfInBounds (dotActor dot).toNat (dotSeq dot)) at_
          (by rw [Array.size_setIfInBounds]; exact hv) (by rw [Array.size_setIfInBounds]; exact hact)
          (by rw [getD_setIfInBounds, if_pos ⟨rfl, hact⟩]; exact dotSeq_le dot) hat (by omega)
      rw [Array.size_setIfInBounds] at hvsz
      have hsub : (end' - at_).toNat = end'.toNat - at_.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr he1)
      obtain ⟨out, hdown, hosz, hd1, hd2⟩ := words_shift_down_spec cloud end' count (end' - at_) hc
        (by rw [hsub]; omega) he2 hcount fuel (by omega)
      rw [hsub] at hd1 hd2
      have hcnt : (count - (end' - at_)).toNat = count.toNat - (end'.toNat - at_.toNat) := by
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hsub]; omega), hsub]
      have hmaxn := hmax'
      rw [UInt64.le_iff_toNat_le, seq_max_toNat] at hmaxn
      have hv1 := toNat_succ64 (vv'.getD (dotActor dot).toNat 0) (by omega)
      -- What is left of the cloud is kept under the new vector.
      have hkR : ∀ d, d ∈ (cloud.toList.drop end'.toNat).take (count.toNat - end'.toNat) →
          Kept vv' d := by
        intro d hd
        obtain ⟨q, hq1, hq2, rfl⟩ := (mem_slice_iff cloud 0 end'.toNat count.toNat hcount d).mp hd
        have hin : cloud.getD q 0 ∈ cloud.toList.take count.toNat := (hmemp _).mpr ⟨q, hq2, rfl⟩
        have hgap := (val.compact _ hin).2
        apply kept_of_gap
        by_cases ha : (dotActor (cloud.getD q 0)).toNat = (dotActor dot).toNat
        · have ha' : dotActor (cloud.getD q 0) = dotActor dot := UInt32.toNat.inj ha
          have hst := hstop (by omega)
          rw [ha]
          have hfirst : dotActor (cloud.getD end'.toNat 0) = dotActor dot →
              (vv'.getD (dotActor dot).toNat 0).toNat + 1 < (dotSeq (cloud.getD end'.toNat 0)).toNat := by
            intro h
            have hn : ¬ dotSeq (cloud.getD end'.toNat 0) ≤ vv'.getD (dotActor dot).toNat 0 + 1 :=
              fun h' => hst ⟨h, h'⟩
            rw [UInt64.le_iff_toNat_le, hv1] at hn
            omega
          by_cases hqe : q = end'.toNat
          · rw [hqe] at ha' ⊢; exact hfirst ha'
          · have hlt := hsorted end'.toNat q (by omega) hq2
            by_cases hae : dotActor (cloud.getD end'.toNat 0) = dotActor dot
            · have := dot_lt_seq _ _ hlt (by rw [hae, ha'])
              rw [UInt64.lt_iff_toNat_lt] at this
              have := hfirst hae
              omega
            · exfalso
              have h1 := actor_mono _ _ (habove end'.toNat he1 (by omega))
              have h2 := actor_mono _ _ (UInt64.le_of_lt hlt)
              rw [ha'] at h2
              exact hae (UInt32.le_antisymm h2 h1)
        · rw [hother _ ha, getD_setIfInBounds, if_neg (fun h => ha h.1.symm)]
          exact hgap
      have hres : compactL vv (gsetUnion (cloud.toList.take count.toNat) [dot]) =
          (vv', cloud.toList.take at_.toNat ++
            (cloud.toList.drop end'.toNat).take (count.toNat - end'.toNat)) := by
        rw [hU hnot, compactL_append_kept _ _ _ hkA, compactL, if_pos hact, if_neg hcov, if_pos hext,
          hcomp, compactL_all_kept _ _ hkR]
      simp only [hb, ↓reduceIte, hloop, Option.bind_some, hdown, hres]
      refine ⟨_, out, rfl, hosz, by rw [hcnt]; omega, fun _ => by rw [hcnt]; omega, ?_⟩
      rw [hcnt]
      exact take_eq_splice cloud out at_.toNat end'.toNat count.toNat he1 he2 hcount hosz
        (fun p hp => hd1 p (by omega)) (fun p hp1 hp2 => hd2 p (by omega) hp2)
    · have hb : (dotSeq dot - vv.getD (dotActor dot).toNat 0 == 1) = false := beq_false_of_ne hext
      have hkdot : Kept vv dot := fun _ => ⟨hcov, hext⟩
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hpres : at_.toNat < count.toNat ∧ cloud.getD at_.toNat 0 = dot
      · -- Already in the cloud.
        have hin := hfound.mpr hpres
        have hb2 : (decide (at_ < count) && (cloud.getD at_.toNat 0 == dot)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt32.lt_iff_toNat_lt]; exact hpres
        have hUeq : gsetUnion (cloud.toList.take count.toNat) [dot] = cloud.toList.take count.toNat := by
          apply gsetOf_inj _ _ (gsetUnion_valid _ _ val.cloud_sorted (List.pairwise_singleton _ _))
            val.cloud_sorted
          funext x
          apply propext
          show x ∈ gsetUnion _ _ ↔ x ∈ _
          rw [gsetUnion_mem, List.mem_singleton]
          exact ⟨fun h => h.elim id (fun h => h ▸ hin), Or.inl⟩
        simp only [hb2, ↓reduceIte, Option.bind_some, hUeq, compactL_all_kept _ _ hkept]
        exact ⟨count, cloud, rfl, rfl, by omega, fun _ => Nat.le_refl _, rfl⟩
      · -- A new cloud dot.
        have hnot : ¬ dot ∈ cloud.toList.take count.toNat := fun h => hpres (hfound.mp h)
        have hb2 : (decide (at_ < count) && (cloud.getD at_.toNat 0 == dot)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
            UInt32.lt_iff_toNat_lt]
          by_cases h : at_.toNat < count.toNat
          · exact Or.inr (fun h' => hpres ⟨h, h'⟩)
          · exact Or.inl h
        have hneeds : NeedsRoom vv (cloud.toList.take count.toNat) dot :=
          ⟨fun h => h.elim (fun h' => hcov h'.2) hnot, hext⟩
        have hroom' := hroom hneeds
        obtain ⟨o1, hshift, _, _⟩ := words_shift_up_spec cloud at_ count hc hat hroom' fuel (by omega)
        obtain ⟨hsz, htake⟩ := gset_insert_take cloud o1 count at_ dot hc hroom' val.cloud_sorted fuel
          (by omega) hlow hshift hnot hb2
        have hall : ∀ d, d ∈ gsetUnion (cloud.toList.take count.toNat) [dot] → Kept vv d := by
          intro d hd
          rcases (gsetUnion_mem _ _ d).mp hd with h | h
          · exact hkept d h
          · rw [List.mem_singleton.mp h]; exact hkdot
        have hc1 := toNat_succ count (by omega)
        simp only [hb2, Bool.false_eq_true, ↓reduceIte, hshift, Option.bind_some,
          compactL_all_kept _ _ hall]
        exact ⟨_, _, rfl, hsz, by rw [hc1]; omega, fun hn => absurd hneeds hn, by rw [hc1]; exact htake⟩

/-! ## States under `ctx_add` -/

/-- A state with one more dot in its context, as `ctx_add` leaves it. -/
def addDot (s : DotsState) (dot : UInt64) : DotsState :=
  ⟨s.entries, (compactL s.vv (gsetUnion s.cloud [dot])).1,
    (compactL s.vv (gsetUnion s.cloud [dot])).2⟩

theorem addDot_vv_size (s : DotsState) (dot : UInt64) : (addDot s dot).vv.size = s.vv.size :=
  compactL_size _ _

theorem addDot_has (s : DotsState) (dot w : UInt64) :
    ctxHas (addDot s dot).vv (addDot s dot).cloud w ↔ ctxHas s.vv s.cloud w ∨ w = dot :=
  ctx_add_has s.vv s.cloud dot w

/-- **Adding a dot of an actor of the vector keeps a checked state
checked.** -/
theorem addDot_checked (s : DotsState) (dot : UInt64) (c : DotsChecked s)
    (hact : (dotActor dot).toNat < s.vv.size) : DotsChecked (addDot s dot) := by
  have cv := ctx_add_valid s.vv s.cloud dot ⟨c.1.cloud_sorted, c.1.seqs, c.1.compact⟩ hact
  refine ⟨⟨c.1.entries_sorted, cv.cloud_sorted, ?_, cv.seqs, cv.compact⟩, ?_⟩
  · rw [addDot_vv_size]; exact c.1.actors
  · intro e he
    have := c.2 e he
    exact ⟨this.1, by rw [addDot_vv_size]; exact this.2.1, (addDot_has s dot e.dot).mpr (Or.inl this.2.2)⟩

/-- A dot that takes a cloud word after another dot was added took one
before, and is not that dot. -/
theorem needs_after_add (s : DotsState) (c : DotsChecked s) (dot d : UInt64)
    (hact : (dotActor dot).toNat < s.vv.size) (hd : (dotActor d).toNat < s.vv.size)
    (h : NeedsRoom (addDot s dot).vv (addDot s dot).cloud d) : NeedsRoom s.vv s.cloud d := by
  have h1 : ¬ ctxHas s.vv s.cloud d := fun hc => h.1 ((addDot_has s dot d).mpr (Or.inl hc))
  refine ⟨h1, fun hext => ?_⟩
  have hnc : ¬ dotSeq d ≤ s.vv.getD (dotActor d).toNat 0 := fun hle => h1 (Or.inl ⟨hd, hle⟩)
  have hnat := (extends_iff _ _ hnc).mp hext
  have hmono := ctx_vv_le s (addDot s dot) c.1 (addDot_checked s dot c hact).1
    (addDot_vv_size s dot).symm (fun w hw => (addDot_has s dot w).mpr (Or.inl hw)) _ hd
  by_cases heq : ((addDot s dot).vv.getD (dotActor d).toNat 0).toNat =
      (s.vv.getD (dotActor d).toNat 0).toNat
  · exact h.2 (by rw [UInt64.toNat.inj heq]; exact hext)
  · exact h.1 (Or.inl ⟨by rw [addDot_vv_size]; exact hd, by rw [UInt64.le_iff_toNat_le]; omega⟩)

/-- The number of dots of a list that take a cloud word, each counted
against the same context: what the checking loop of `dots_apply_delta`
adds up. -/
def needCount (vv : Array UInt64) (cl : List UInt64) : List UInt64 → Nat
  | [] => 0
  | d :: ds => (if NeedsRoom vv cl d then 1 else 0) + needCount vv cl ds

theorem needCount_append (vv : Array UInt64) (cl : List UInt64) (a b : List UInt64) :
    needCount vv cl (a ++ b) = needCount vv cl a + needCount vv cl b := by
  induction a with
  | nil => simp [needCount]
  | cons d a ih => simp only [List.cons_append, needCount, ih]; omega

/-- Adding a dot does not raise the count of the dots that remain. -/
theorem needCount_after_add (s : DotsState) (c : DotsChecked s) (dot : UInt64)
    (hact : (dotActor dot).toNat < s.vv.size) : ∀ (ds : List UInt64),
    (∀ d, d ∈ ds → (dotActor d).toNat < s.vv.size) →
    needCount (addDot s dot).vv (addDot s dot).cloud ds ≤ needCount s.vv s.cloud ds := by
  intro ds
  induction ds with
  | nil => intro _; exact Nat.le_refl _
  | cons d ds ih =>
    intro h
    have ih' := ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd'))
    simp only [needCount]
    by_cases hn : NeedsRoom (addDot s dot).vv (addDot s dot).cloud d
    · rw [if_pos hn, if_pos (needs_after_add s c dot d hact (h d List.mem_cons_self) hn)]
      omega
    · rw [if_neg hn]
      split <;> omega

/-! ## `dots_apply_delta`: the checking loop -/

theorem apply_loop1_off (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (dead : Array Dotted) (need : UInt32) (tight frees : Bool) (i : UInt32) (fuel : Nat) :
    dots_apply_delta.loop1 entries size vv cloud dead false need tight frees i (fuel + 1) =
      some (entries, vv, cloud, false, need, frees, i) := by
  unfold dots_apply_delta.loop1
  simp

/-- A dead dot whose actor is outside the vector ends the checking loop. -/
theorem apply_loop1_stop (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (dead : Array Dotted) (need : UInt32) (tight frees : Bool) (i : UInt32) (fuel : Nat)
    (hv : vv.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hi : i.toNat < dead.size)
    (hact : ¬ (dotActor (dead.getD i.toNat default).dot).toNat < vv.size) :
    dots_apply_delta.loop1 entries size vv cloud dead true need tight frees i (fuel + 2) =
      some (entries, vv, cloud, false, need, frees, i + 1) := by
  unfold dots_apply_delta.loop1
  have hcd : decide (i < dead.size.toUInt32) = true :=
    decide_eq_true ((lt_size_iff dead hd i).mpr hi)
  have hr : decide (dotActor (dead.getD i.toNat default).dot ≥ vv.size.toUInt32) = true := by
    apply decide_eq_true
    show vv.size.toUInt32 ≤ _
    rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hv]; omega
  simp only [hcd, Bool.and_self, ↓reduceIte, dot_actor_eq, Option.bind_eq_bind, Option.bind_some, hr,
    Option.pure_def, apply_loop1_off]

/-- One round of the checking loop on a dead dot whose actor is in the
vector: the dot is counted when it takes a cloud word, and `frees` records
a dead entry the store holds. -/
theorem apply_loop1_step (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (dead : Array Dotted) (need : UInt32) (tight frees : Bool) (i : UInt32) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hd : dead.size < 2 ^ 32) (hcount : size.count.toNat ≤ entries.size)
    (hcc : size.cloud.toNat ≤ cloud.size)
    (hes : EntriesSorted (entries.toList.take size.count.toNat))
    (hcs : (cloud.toList.take size.cloud.toNat).Pairwise (· < ·))
    (hi : i.toNat < dead.size)
    (hact : (dotActor (dead.getD i.toNat default).dot).toNat < vv.size)
    (hf : size.count.toNat + size.cloud.toNat < fuel) :
    ∃ b : Bool, (b = true ↔ dead.getD i.toNat default ∈ entries.toList.take size.count.toNat) ∧
      dots_apply_delta.loop1 entries size vv cloud dead true need tight frees i (fuel + 1) =
        dots_apply_delta.loop1 entries size vv cloud dead true
          (if NeedsRoom vv (cloud.toList.take size.cloud.toNat) (dead.getD i.toNat default).dot
            then need + 1 else need) tight (frees || (tight && b)) (i + 1) fuel := by
  have hcd : decide (i < dead.size.toUInt32) = true :=
    decide_eq_true ((lt_size_iff dead hd i).mpr hi)
  have hr : decide (dotActor (dead.getD i.toNat default).dot ≥ vv.size.toUInt32) = false := by
    apply decide_eq_false
    show ¬ vv.size.toUInt32 ≤ _
    rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hv]; omega
  have hspan := ctx_contains_span_spec vv cloud size.cloud hv hc hcc hcs
    (dead.getD i.toNat default).dot fuel (by omega)
  obtain ⟨at_, hfind, _, hfiff, _⟩ := dots_find_spec entries size.count he hcount hes
    (dead.getD i.toNat default) fuel (by omega)
  refine ⟨decide (at_ < size.count), by rw [decide_eq_true_eq, UInt32.lt_iff_toNat_lt]; exact hfiff, ?_⟩
  conv => lhs; unfold dots_apply_delta.loop1
  simp only [hcd, Bool.and_self, ↓reduceIte, dot_actor_eq, dot_seq_eq, Option.bind_eq_bind,
    Option.bind_some, hr, Bool.false_eq_true, Option.pure_def, hspan, hfind]
  by_cases hctx : ctxHas vv (cloud.toList.take size.cloud.toNat) (dead.getD i.toNat default).dot
  · have hn : ¬ NeedsRoom vv (cloud.toList.take size.cloud.toNat) (dead.getD i.toNat default).dot :=
      fun h => h.1 hctx
    cases frees <;> cases tight <;>
      simp only [decide_eq_true hctx, if_neg hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.bind_some, Bool.false_or, Bool.true_or, Bool.true_and, Bool.false_and]
  · by_cases hext : dotSeq (dead.getD i.toNat default).dot -
        vv.getD (dotActor (dead.getD i.toNat default).dot).toNat 0 = 1
    · have hn : ¬ NeedsRoom vv (cloud.toList.take size.cloud.toNat) (dead.getD i.toNat default).dot :=
        fun h => h.2 hext
      cases frees <;> cases tight <;>
        simp only [decide_eq_false hctx, hext, bne_self_eq_false, if_neg hn, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, Option.bind_some, Bool.false_or, Bool.true_or,
          Bool.true_and, Bool.false_and]
    · have hn : NeedsRoom vv (cloud.toList.take size.cloud.toNat) (dead.getD i.toNat default).dot :=
        ⟨hctx, hext⟩
      have hb : (dotSeq (dead.getD i.toNat default).dot -
          vv.getD (dotActor (dead.getD i.toNat default).dot).toNat 0 != 1) = true :=
        bne_iff_ne.mpr hext
      cases frees <;> cases tight <;>
        simp only [decide_eq_false hctx, hb, if_pos hn, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, Option.bind_some, Bool.false_or, Bool.true_or, Bool.true_and, Bool.false_and]

/-- **The checking loop of `dots_apply_delta`**, started in range: it
writes nothing; it ends in range exactly when every remaining dead dot
names an actor of the vector, and then `need` has grown by the number of
remaining dead dots that take a cloud word (`needCount`) and `frees` says
whether, in a tight store, some remaining dead entry is held. -/
theorem apply_loop1 (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (dead : Array Dotted) (tight : Bool)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hd : dead.size < 2 ^ 32) (hcount : size.count.toNat ≤ entries.size)
    (hcc : size.cloud.toNat ≤ cloud.size)
    (hes : EntriesSorted (entries.toList.take size.count.toNat))
    (hcs : (cloud.toList.take size.cloud.toNat).Pairwise (· < ·)) (fuel : Nat) :
    ∀ (i need : UInt32) (frees : Bool), i.toNat ≤ dead.size →
    (dead.size - i.toNat) + size.count.toNat + size.cloud.toNat + 1 < fuel →
    ∃ inr need' frees' i',
      dots_apply_delta.loop1 entries size vv cloud dead true need tight frees i fuel =
        some (entries, vv, cloud, inr, need', frees', i') ∧
      (inr = true ↔ ∀ x, x ∈ dead.toList.drop i.toNat → (dotActor x.dot).toNat < vv.size) ∧
      (inr = true → need.toNat + (dead.size - i.toNat) < 2 ^ 32 →
        need'.toNat = need.toNat + needCount vv (cloud.toList.take size.cloud.toNat)
          ((dead.toList.drop i.toNat).map (·.dot))) ∧
      (inr = true → (frees' = true ↔ frees = true ∨ (tight = true ∧
        ∃ x, x ∈ dead.toList.drop i.toNat ∧ x ∈ entries.toList.take size.count.toNat))) := by
  induction fuel with
  | zero => intro i need frees _ hf; omega
  | succ fuel ih =>
    intro i need frees hi hf
    by_cases hlt : i.toNat < dead.size
    · have hdrop := drop_cons_getD dead i.toNat default hlt
      have hi1 := toNat_succ i (by omega)
      by_cases hact : (dotActor (dead.getD i.toNat default).dot).toNat < vv.size
      · obtain ⟨b, hb, hstep⟩ := apply_loop1_step entries size vv cloud dead need tight frees i fuel he
          hv hc hd hcount hcc hes hcs hlt hact (by omega)
        obtain ⟨inr, need', frees', i', heq, h1, h2, h3⟩ := ih (i + 1)
          (if NeedsRoom vv (cloud.toList.take size.cloud.toNat) (dead.getD i.toNat default).dot
            then need + 1 else need) (frees || (tight && b)) (by omega) (by omega)
        rw [hi1] at h1 h2 h3
        refine ⟨inr, need', frees', i', by rw [hstep]; exact heq, ?_, ?_, ?_⟩
        · rw [h1, hdrop]
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨fun h => ⟨hact, h⟩, fun h => h.2⟩
        · intro hin hov
          rw [hdrop, List.map_cons, needCount]
          by_cases hn : NeedsRoom vv (cloud.toList.take size.cloud.toNat)
              (dead.getD i.toNat default).dot
          · rw [if_pos hn] at h2 ⊢
            have e := toNat_succ need (by omega)
            have := h2 hin (by rw [e]; omega)
            rw [this, e]; omega
          · rw [if_neg hn] at h2 ⊢
            have := h2 hin (by omega)
            rw [this]; omega
        · intro hin
          rw [h3 hin, hdrop]
          simp only [Bool.or_eq_true, Bool.and_eq_true, hb, List.mem_cons, exists_eq_or_imp]
          grind
      · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        rw [apply_loop1_stop entries size vv cloud dead need tight frees i f hv hd hlt hact]
        refine ⟨false, need, frees, i + 1, rfl, ?_, fun h => absurd h (by simp),
          fun h => absurd h (by simp)⟩
        constructor
        · intro h; cases h
        · intro h; exact absurd (h _ (by rw [hdrop]; exact List.mem_cons_self)) hact
    · have hcd : decide (i < dead.size.toUInt32) = false :=
        decide_eq_false (fun h => hlt ((lt_size_iff dead hd i).mp h))
      have hnil := drop_size dead i.toNat (by omega)
      unfold dots_apply_delta.loop1
      simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨true, need, frees, i, rfl, ?_, ?_, ?_⟩
      · rw [hnil]; simp
      · intro _ _; rw [hnil]; rfl
      · intro _; rw [hnil]; simp

/-! ## `dots_apply_delta`: the dead entries -/

/-- One dead entry applied to a state: the entry leaves the store and its
dot joins the context. -/
def applyDead (s : DotsState) (x : Dotted) : DotsState :=
  addDot ⟨s.entries.filter (· ≠ x), s.vv, s.cloud⟩ x.dot

theorem applyDead_checked (s : DotsState) (x : Dotted) (c : DotsChecked s)
    (hact : (dotActor x.dot).toNat < s.vv.size) : DotsChecked (applyDead s x) :=
  addDot_checked _ _
    ⟨⟨List.Pairwise.sublist List.filter_sublist c.1.entries_sorted, c.1.cloud_sorted, c.1.actors,
        c.1.seqs, c.1.compact⟩,
      fun e he => c.2 e (List.mem_filter.mp he).1⟩ hact

/-- **The dead entries applied one after another**: the state stays
checked, the vector keeps its length, the entries left are those not listed
dead, and the context has gained exactly the dead dots. -/
theorem foldl_applyDead (ds : List Dotted) : ∀ (s : DotsState), DotsChecked s →
    (∀ x, x ∈ ds → (dotActor x.dot).toNat < s.vv.size) →
    DotsChecked (ds.foldl applyDead s) ∧ (ds.foldl applyDead s).vv.size = s.vv.size ∧
    (∀ e, e ∈ (ds.foldl applyDead s).entries ↔ e ∈ s.entries ∧ ¬ e ∈ ds) ∧
    (∀ w, ctxHas (ds.foldl applyDead s).vv (ds.foldl applyDead s).cloud w ↔
      ctxHas s.vv s.cloud w ∨ ∃ x, x ∈ ds ∧ w = x.dot) := by
  induction ds with
  | nil => intro s c _; exact ⟨c, rfl, fun e => by simp, fun w => by simp⟩
  | cons x ds ih =>
    intro s c h
    have hx := h x List.mem_cons_self
    have hsz : (applyDead s x).vv.size = s.vv.size := addDot_vv_size _ _
    obtain ⟨h1, h2, h3, h4⟩ := ih (applyDead s x) (applyDead_checked s x c hx)
      (fun y hy => by rw [hsz]; exact h y (List.mem_cons_of_mem x hy))
    refine ⟨h1, by rw [List.foldl_cons, h2, hsz], fun e => ?_, fun w => ?_⟩
    · rw [List.foldl_cons, h3]
      simp only [applyDead, addDot, List.mem_filter, decide_eq_true_eq, List.mem_cons]
      grind
    · rw [List.foldl_cons, h4]
      have := addDot_has ⟨s.entries.filter (· ≠ x), s.vv, s.cloud⟩ x.dot w
      simp only [applyDead, List.mem_cons] at this ⊢
      rw [this]
      grind

/-- Removing the one occurrence of an entry from a sorted list. -/
theorem filter_ne_mid (A B : List Dotted) (x : Dotted) (hs : EntriesSorted (A ++ x :: B)) :
    (A ++ x :: B).filter (· ≠ x) = A ++ B := by
  unfold EntriesSorted at hs
  rw [List.pairwise_append] at hs
  obtain ⟨_, h2, h3⟩ := hs
  rw [List.filter_append, List.filter_cons_of_neg (by simp)]
  congr 1 <;> apply List.filter_eq_self.mpr
  · intro a ha
    simp only [decide_eq_true_eq]
    intro h
    exact dottedLess_irrefl x (h ▸ h3 a ha x List.mem_cons_self)
  · intro b hb
    simp only [decide_eq_true_eq]
    intro h
    exact dottedLess_irrefl x (h ▸ (List.pairwise_cons.mp h2).1 b hb)

theorem take_split_at (entries : Array Dotted) (n a : Nat) (hn : n ≤ entries.size) (ha : a < n) :
    entries.toList.take n =
      (entries.toList.take n).take a ++
        entries.getD a default :: (entries.toList.take n).drop (a + 1) := by
  conv => lhs; rw [← List.take_append_drop a (entries.toList.take n)]
  congr 1
  rw [List.drop_take, drop_cons_getD entries a default (by omega),
    show n - a = (n - (a + 1)) + 1 by omega, List.take_succ_cons, List.drop_take]

/-- One round of the applying loop: the dead entry is removed if the store
holds it, and its dot is added to the context. `ctx_add` is called with its
actor inside the vector and with room whenever the dot takes a cloud word:
the two conditions it relies on. -/
theorem apply_loop2_step (entries : Array Dotted) (vv cloud : Array UInt64) (dead : Array Dotted)
    (i count cc : UInt32) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size) (hcc : cc.toNat ≤ cloud.size)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hi : i.toNat < dead.size)
    (hact : (dotActor (dead.getD i.toNat default).dot).toNat < vv.size)
    (hroom : NeedsRoom vv (cloud.toList.take cc.toNat) (dead.getD i.toNat default).dot →
      cc.toNat < cloud.size)
    (hf : entries.size + cloud.size + 2 < fuel) :
    ∃ entries' cloud' count' cc',
      dots_apply_delta.loop2 entries vv cloud dead i count cc (fuel + 1) =
        dots_apply_delta.loop2 entries'
          (compactL vv (gsetUnion (cloud.toList.take cc.toNat) [(dead.getD i.toNat default).dot])).1
          cloud' dead (i + 1) count' cc' fuel ∧
      entries'.size = entries.size ∧ cloud'.size = cloud.size ∧
      count'.toNat ≤ count.toNat ∧ cc'.toNat ≤ cloud.size ∧
      (dead.getD i.toNat default ∈ entries.toList.take count.toNat → count'.toNat < count.toNat) ∧
      cc'.toNat ≤ cc.toNat +
        (if NeedsRoom vv (cloud.toList.take cc.toNat) (dead.getD i.toNat default).dot then 1 else 0) ∧
      liveOf entries' count'
          (compactL vv (gsetUnion (cloud.toList.take cc.toNat) [(dead.getD i.toNat default).dot])).1
          (cloud'.toList.take cc'.toNat) =
        applyDead (liveOf entries count vv (cloud.toList.take cc.toNat))
          (dead.getD i.toNat default) := by
  have hcd : decide (i < dead.size.toUInt32) = true :=
    decide_eq_true ((lt_size_iff dead hd i).mpr hi)
  obtain ⟨at_, hfind, _, hfiff, hget⟩ := dots_find_spec entries count he hcount c.1.entries_sorted
    (dead.getD i.toNat default) fuel (by omega)
  obtain ⟨cc', cloud', hadd, hcsz, hcc1, hcc2, hctake⟩ := ctx_add_room vv cloud cc
    (dead.getD i.toNat default).dot hv hc hcc ⟨c.1.cloud_sorted, c.1.seqs, c.1.compact⟩ hact hroom
    fuel (by omega)
  have hccle : cc'.toNat ≤ cloud.size := by
    by_cases hn : NeedsRoom vv (cloud.toList.take cc.toNat) (dead.getD i.toNat default).dot
    · have := hroom hn; omega
    · have := hcc2 hn; omega
  have hccif : cc'.toNat ≤ cc.toNat +
      (if NeedsRoom vv (cloud.toList.take cc.toNat) (dead.getD i.toNat default).dot then 1 else 0) := by
    by_cases hn : NeedsRoom vv (cloud.toList.take cc.toNat) (dead.getD i.toNat default).dot
    · rw [if_pos hn]; exact hcc1
    · rw [if_neg hn]; exact hcc2 hn
  by_cases hin : at_.toNat < count.toNat
  · have ha1 := toNat_succ at_ (by omega)
    have h1 : (1 : UInt32).toNat = 1 := rfl
    obtain ⟨o1, hshift, hosz, hd1, hd2, _⟩ := dots_shift_down_spec entries (at_ + 1) count 1 he
      (by rw [ha1, h1]; omega) (by rw [ha1]; omega) hcount fuel (by omega)
    rw [ha1, h1] at hd1 hd2
    have hc1 := toNat_pred count (by omega)
    have t := take_eq_remove entries o1 default at_.toNat (at_.toNat + 1) count.toNat (by omega)
      (by omega) hcount hosz (fun p hp => hd1 p (by omega))
      (fun p hp1 hp2 => by
        have := hd2 p (by omega) (by omega)
        rw [this]; congr 1; omega)
    rw [show count.toNat - (at_.toNat + 1 - at_.toNat) = count.toNat - 1 by omega,
      clear_live_eq _ _ _ _ (by omega) (by omega)] at t
    have hsplit := take_split_at entries count.toNat at_.toNat hcount hin
    rw [hget hin] at hsplit
    have hfil := filter_ne_mid _ _ (dead.getD i.toNat default)
      (by rw [← hsplit]; exact c.1.entries_sorted)
    rw [← hsplit] at hfil
    refine ⟨o1, cloud', count - 1, cc', ?_, hosz, hcsz, by omega, hccle, fun _ => by omega, hccif, ?_⟩
    · conv => lhs; unfold dots_apply_delta.loop2
      simp only [hcd, ↓reduceIte, Option.bind_eq_bind, hfind, Option.bind_some,
        decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hin), hshift, Option.pure_def, hadd]
    · simp only [liveOf, applyDead, addDot, hc1, t, hfil, hctake]
  · have hnot : ¬ dead.getD i.toNat default ∈ entries.toList.take count.toNat :=
      fun h => hin (hfiff.mpr h)
    have hfil : (entries.toList.take count.toNat).filter (· ≠ dead.getD i.toNat default) =
        entries.toList.take count.toNat := by
      apply List.filter_eq_self.mpr
      intro a ha
      simp only [decide_eq_true_eq]
      exact fun h => hnot (h ▸ ha)
    refine ⟨entries, cloud', count, cc', ?_, rfl, hcsz, Nat.le_refl _, hccle,
      fun h => absurd h hnot, hccif, ?_⟩
    · conv => lhs; unfold dots_apply_delta.loop2
      simp only [hcd, ↓reduceIte, Option.bind_eq_bind, hfind, Option.bind_some,
        decide_eq_false (fun h => hin (UInt32.lt_iff_toNat_lt.mp h)), Bool.false_eq_true,
        Option.pure_def, hadd]
    · simp only [liveOf, applyDead, addDot, hfil, hctake]

/-- **The applying loop of `dots_apply_delta`.** From a checked state, with
every remaining dead dot's actor in the vector and free cloud words for the
remaining dead dots and the dots of `rest` that take one (`needCount`
against the current context): the loop ends, the live state it leaves is
the remaining dead entries applied one after another (`applyDead`), the
count has dropped if the store held one of them, and the cloud still has
room for the dots of `rest` that take a word. -/
theorem apply_loop2 (dead : Array Dotted) (hd : dead.size < 2 ^ 32) (n E C : Nat)
    (hE : E < 2 ^ 32) (hC : C < 2 ^ 32) (hn : n < 2 ^ 32) (rest : List UInt64)
    (hrest : ∀ d, d ∈ rest → (dotActor d).toNat < n) (fuel : Nat) :
    ∀ (i : UInt32) (entries : Array Dotted) (vv cloud : Array UInt64) (count cc : UInt32),
    entries.size = E → cloud.size = C → vv.size = n → i.toNat ≤ dead.size →
    count.toNat ≤ E → cc.toNat ≤ C →
    DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)) →
    (∀ x, x ∈ dead.toList.drop i.toNat → (dotActor x.dot).toNat < n) →
    cc.toNat + needCount vv (cloud.toList.take cc.toNat)
      ((dead.toList.drop i.toNat).map (·.dot) ++ rest) ≤ C →
    (dead.size - i.toNat) + E + C + 2 < fuel →
    ∃ entries' vv' cloud' i' count' cc',
      dots_apply_delta.loop2 entries vv cloud dead i count cc fuel =
        some (entries', vv', cloud', i', count', cc') ∧
      entries'.size = E ∧ cloud'.size = C ∧ count'.toNat ≤ count.toNat ∧ cc'.toNat ≤ C ∧
      ((∃ x, x ∈ dead.toList.drop i.toNat ∧ x ∈ entries.toList.take count.toNat) →
        count'.toNat < count.toNat) ∧
      liveOf entries' count' vv' (cloud'.toList.take cc'.toNat) =
        (dead.toList.drop i.toNat).foldl applyDead
          (liveOf entries count vv (cloud.toList.take cc.toNat)) ∧
      cc'.toNat + needCount vv' (cloud'.toList.take cc'.toNat) rest ≤ C := by
  induction fuel with
  | zero => intro i _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro i entries vv cloud count cc hes hcs hvs hi hcount hcc c hin hneed hf
    by_cases hlt : i.toNat < dead.size
    · have hdrop := drop_cons_getD dead i.toNat default hlt
      have hi1 := toNat_succ i (by omega)
      rw [hdrop] at hin hneed ⊢
      have hact := hin _ List.mem_cons_self
      simp only [List.map_cons, List.cons_append, needCount] at hneed
      obtain ⟨entries', cloud', count', cc', hstep, hes', hcs', hcnt, hccle, hfound, hccif, hlive⟩ :=
        apply_loop2_step entries vv cloud dead i count cc fuel (by omega) (by omega) (by omega) hd
          (by omega) (by omega) c hlt (by rw [hvs]; exact hact)
          (fun hnr => by rw [if_pos hnr] at hneed; omega) (by omega)
      have hT : DotsChecked ⟨(entries.toList.take count.toNat).filter (· ≠ dead.getD i.toNat default),
          vv, cloud.toList.take cc.toNat⟩ :=
        ⟨⟨List.Pairwise.sublist List.filter_sublist c.1.entries_sorted, c.1.cloud_sorted,
            c.1.actors, c.1.seqs, c.1.compact⟩,
          fun e he => c.2 e (List.mem_filter.mp he).1⟩
      have hcl : cloud'.toList.take cc'.toNat =
          (compactL vv (gsetUnion (cloud.toList.take cc.toNat)
            [(dead.getD i.toNat default).dot])).2 := congrArg DotsState.cloud hlive
      have hmono := needCount_after_add _ hT (dead.getD i.toNat default).dot
        (by show _ < vv.size; rw [hvs]; exact hact)
        ((dead.toList.drop (i.toNat + 1)).map (·.dot) ++ rest) (by
          intro d hd'
          show _ < vv.size
          rw [hvs]
          rcases List.mem_append.mp hd' with h | h
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
            exact hin y (List.mem_cons_of_mem _ hy)
          · exact hrest d h)
      simp only [addDot] at hmono
      rw [← hcl] at hmono
      have hc' := applyDead_checked _ _ c (by show _ < vv.size; rw [hvs]; exact hact)
      rw [← hlive] at hc'
      obtain ⟨e2, v2, c2, i2, n2, k2, heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih (i + 1) entries' _ cloud'
        count' cc' (by omega) (by omega) (by rw [compactL_size]; exact hvs) (by omega) (by omega)
        (by omega) hc' (by rw [hi1]; exact fun x hx => hin x (List.mem_cons_of_mem _ hx))
        (by rw [hi1]; omega) (by omega)
      rw [hi1] at h5 h6
      refine ⟨e2, v2, c2, i2, n2, k2, by rw [hstep]; exact heq, h1, h2, by omega, h4, ?_, ?_, h7⟩
      · rintro ⟨x, hx, hxL⟩
        by_cases hfx : dead.getD i.toNat default ∈ entries.toList.take count.toNat
        · have := hfound hfx; omega
        · rcases List.mem_cons.mp hx with h | h
          · exact absurd (h ▸ hxL) hfx
          · have hx' : x ∈ entries'.toList.take count'.toNat := by
              have := congrArg DotsState.entries hlive
              simp only [applyDead, addDot] at this
              rw [this, List.mem_filter, decide_eq_true_eq]
              exact ⟨hxL, fun hxe => hfx (hxe ▸ hxL)⟩
            have := h5 ⟨x, h, hx'⟩
            omega
      · rw [h6, hlive, List.foldl_cons]
    · have hcd : decide (i < dead.size.toUInt32) = false :=
        decide_eq_false (fun h => hlt ((lt_size_iff dead hd i).mp h))
      have hnil := drop_size dead i.toNat (by omega)
      rw [hnil] at hneed ⊢
      unfold dots_apply_delta.loop2
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨entries, vv, cloud, i, count, cc, rfl, hes, hcs, Nat.le_refl _, hcc, ?_, rfl, ?_⟩
      · rintro ⟨x, hx, _⟩; cases hx
      · simpa using hneed

/-! ## `dots_apply_delta` -/

/-- The live entry of a delta is new to a context: there is one, its actor
is in the vector, and the context does not hold its dot. This is the
`fresh` of `dots_apply_delta`. -/
def Fresh (vv : Array UInt64) (cl : List UInt64) (has_live : Bool) (live : Dotted) : Prop :=
  has_live = true ∧ (dotActor live.dot).toNat < vv.size ∧ ¬ ctxHas vv cl live.dot

instance (vv : Array UInt64) (cl : List UInt64) (has_live : Bool) (live : Dotted) :
    Decidable (Fresh vv cl has_live live) := by
  unfold Fresh; infer_instance

/-- Every dot of the delta names an actor of the vector. -/
def DeltaInRange (vv : Array UInt64) (has_live : Bool) (live : Dotted) (dead : List Dotted) : Prop :=
  (has_live = true → (dotActor live.dot).toNat < vv.size) ∧
    ∀ x, x ∈ dead → (dotActor x.dot).toNat < vv.size

/-- The dots `dots_apply_delta` counts against the cloud's free space: the
live dot when it is fresh, and the dead dots. -/
def deltaDots (vv : Array UInt64) (cl : List UInt64) (has_live : Bool) (live : Dotted)
    (dead : List Dotted) : List UInt64 :=
  (if Fresh vv cl has_live live then [live.dot] else []) ++ dead.map (·.dot)

/-- `dots_apply_delta` refuses for want of room: more delta dots take a
cloud word than the cloud has free, or the live entry is fresh, the store
is full, and it holds none of the dead entries. -/
def DeltaFull (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64) (has_live : Bool)
    (live : Dotted) (dead : List Dotted) : Prop :=
  cloud.size - size.cloud.toNat <
      needCount vv (cloud.toList.take size.cloud.toNat)
        (deltaDots vv (cloud.toList.take size.cloud.toNat) has_live live dead) ∨
    (Fresh vv (cloud.toList.take size.cloud.toNat) has_live live ∧ size.count.toNat = entries.size ∧
      ∀ x, x ∈ dead → ¬ x ∈ entries.toList.take size.count.toNat)

/-- What `dots_apply_delta` makes of a state `s`, as a relation to the
state `p` it leaves: `p` satisfies everything `dots_valid` checks, has the
same vector length, holds the entries of `s` not listed dead and the live
entry when it is fresh, and its context has gained exactly the delta's
dots. -/
structure Applied (s : DotsState) (has_live : Bool) (live : Dotted) (dead : List Dotted)
    (p : DotsState) : Prop where
  checked : DotsChecked p
  vv_size : p.vv.size = s.vv.size
  entries : ∀ e, e ∈ p.entries ↔
    (e ∈ s.entries ∧ ¬ e ∈ dead) ∨ (Fresh s.vv s.cloud has_live live ∧ e = live)
  ctx : ∀ w, ctxHas p.vv p.cloud w ↔
    ctxHas s.vv s.cloud w ∨ (∃ x, x ∈ dead ∧ w = x.dot) ∨ (has_live = true ∧ w = live.dot)

/-- Inserting an entry with a new dot at its place in a checked state. -/
theorem insert_checked (s : DotsState) (c : DotsChecked s) (a : Nat) (x : Dotted)
    (hbelow : ∀ e, e ∈ s.entries.take a → dottedLess e x = true)
    (habove : ∀ e, e ∈ s.entries.drop a → dottedLess x e = true)
    (hseq : dotSeq x.dot ≠ 0) (hact : (dotActor x.dot).toNat < s.vv.size) :
    DotsChecked (addDot ⟨s.entries.take a ++ x :: s.entries.drop a, s.vv, s.cloud⟩ x.dot) := by
  have cv := ctx_add_valid s.vv s.cloud x.dot ⟨c.1.cloud_sorted, c.1.seqs, c.1.compact⟩ hact
  refine ⟨⟨?_, cv.cloud_sorted, ?_, cv.seqs, cv.compact⟩, ?_⟩
  · show EntriesSorted (s.entries.take a ++ x :: s.entries.drop a)
    unfold EntriesSorted
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.sublist (List.take_sublist _ _) c.1.entries_sorted,
      List.pairwise_cons.mpr ⟨habove,
        List.Pairwise.sublist (List.drop_sublist _ _) c.1.entries_sorted⟩, ?_⟩
    intro e he b hb
    rcases List.mem_cons.mp hb with h | h
    · rw [h]; exact hbelow e he
    · exact dottedLess_trans _ _ _ (hbelow e he) (habove b h)
  · rw [addDot_vv_size]; exact c.1.actors
  · intro e he
    have hsz := addDot_vv_size ⟨s.entries.take a ++ x :: s.entries.drop a, s.vv, s.cloud⟩ x.dot
    have hhas := addDot_has ⟨s.entries.take a ++ x :: s.entries.drop a, s.vv, s.cloud⟩ x.dot e.dot
    rw [hsz, hhas]
    have hold : e ∈ s.entries → dotSeq e.dot ≠ 0 ∧ (dotActor e.dot).toNat < s.vv.size ∧
        (ctxHas s.vv s.cloud e.dot ∨ e.dot = x.dot) :=
      fun h => ⟨(c.2 e h).1, (c.2 e h).2.1, Or.inl (c.2 e h).2.2⟩
    rcases List.mem_append.mp he with h | h
    · exact hold (List.mem_of_mem_take h)
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact ⟨hseq, hact, Or.inr rfl⟩
      · exact hold (List.mem_of_mem_drop h)

/-- A count or a cloud count beyond the storage: `Err(.ShapeMismatch)`,
nothing written. -/
theorem dots_apply_delta_shape (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (has_live : Bool) (live : Dotted) (dead : Array Dotted) (fuel : Nat)
    (he : entries.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (h : entries.size < size.count.toNat ∨ cloud.size < size.cloud.toNat) :
    dots_apply_delta entries size vv cloud has_live live dead fuel =
      some (.Err .ShapeMismatch, entries, vv, cloud) := by
  have hshape : (decide (size.count > entries.size.toUInt32) ||
      decide (size.cloud > cloud.size.toUInt32)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    show entries.size.toUInt32 < size.count ∨ cloud.size.toUInt32 < size.cloud
    rw [UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, size_toUInt32 entries he,
      size_toUInt32 cloud hc]
    exact h
  unfold dots_apply_delta
  simp only [hshape, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]

/-- **`dots_apply_delta`, every outcome.** For a state `dots_valid` accepts
in storage of lengths below `2 ^ 32`, a `dead` span of fewer than
`2 ^ 32 - 1` entries, and fuel above the three lengths plus three:

* some delta dot names an actor outside the vector: `Err(.ActorOutOfRange)`;
* otherwise there is no room (`DeltaFull`): `Err(.Full)`;

each with the entries, the vector and the cloud as they were. Otherwise
`Ok`, and the live state it leaves is `Applied`: checked again, the entries
of the old state not listed dead plus the live entry when it is fresh, the
context enlarged by exactly the delta's dots. -/
theorem dots_apply_delta_spec (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (has_live : Bool) (live : Dotted) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32) (hd : dead.size + 1 < 2 ^ 32)
    (hcount : size.count.toNat ≤ entries.size) (hcc : size.cloud.toNat ≤ cloud.size)
    (c : DotsChecked (liveOf entries size.count vv (cloud.toList.take size.cloud.toNat)))
    (fuel : Nat) (hf : dead.size + entries.size + cloud.size + 3 < fuel) :
    (¬ DeltaInRange vv has_live live dead.toList →
      dots_apply_delta entries size vv cloud has_live live dead fuel =
        some (.Err .ActorOutOfRange, entries, vv, cloud)) ∧
    (DeltaInRange vv has_live live dead.toList →
      DeltaFull entries size vv cloud has_live live dead.toList →
      dots_apply_delta entries size vv cloud has_live live dead fuel =
        some (.Err .Full, entries, vv, cloud)) ∧
    (DeltaInRange vv has_live live dead.toList →
      ¬ DeltaFull entries size vv cloud has_live live dead.toList →
      ∃ sz out out_vv out_cloud,
        dots_apply_delta entries size vv cloud has_live live dead fuel =
          some (.Ok sz, out, out_vv, out_cloud) ∧
        out.size = entries.size ∧ out_cloud.size = cloud.size ∧
        sz.count.toNat ≤ entries.size ∧ sz.cloud.toNat ≤ cloud.size ∧
        Applied (liveOf entries size.count vv (cloud.toList.take size.cloud.toNat)) has_live live
          dead.toList (liveOf out sz.count out_vv (out_cloud.toList.take sz.cloud.toNat))) := by
  have hv : vv.size < 2 ^ 32 := Nat.lt_of_le_of_lt c.1.actors (by omega)
  have hshape : (decide (size.count > entries.size.toUInt32) ||
      decide (size.cloud > cloud.size.toUInt32)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    constructor
    · show ¬ entries.size.toUInt32 < size.count
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32 entries he]; omega
    · show ¬ cloud.size.toUInt32 < size.cloud
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32 cloud hc]; omega
  have hspan := ctx_contains_span_spec vv cloud size.cloud hv hc hcc c.1.cloud_sorted live.dot fuel
    (by omega)
  have ifb1 : ∀ (b c : Bool), (if (!b) = true then some true else some c) = some (!b || c) := by
    intro b c; cases b <;> rfl
  have ifb2 : ∀ (b c : Bool) (x : Array UInt64 × Array UInt64),
      (if b = true then some (c, x) else some (false, x)) = some (b && c, x) := by
    intro b c x; cases b <;> rfl
  have ifb3 : ∀ (b c : Bool), (if b = true then some c else some false) = some (b && c) := by
    intro b c; cases b <;> rfl
  have hz : (0 : UInt32).toNat = 0 := rfl
  unfold dots_apply_delta
  simp only [hshape, Bool.false_eq_true, ↓reduceIte, dot_actor_eq, dot_seq_eq, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, hspan, ifb1, ifb2, ifb3]
  generalize hinr : (!has_live || decide (dotActor live.dot < vv.size.toUInt32)) = inr0
  generalize hfrb : (has_live && inr0 &&
    !decide (ctxHas vv (List.take size.cloud.toNat cloud.toList) live.dot)) = fr
  have hinr' : inr0 = true ↔ (has_live = true → (dotActor live.dot).toNat < vv.size) := by
    rw [← hinr, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, lt_size_iff vv hv]
    cases has_live <;> simp
  have hfr' : fr = true ↔ Fresh vv (cloud.toList.take size.cloud.toNat) has_live live := by
    rw [← hfrb, Bool.and_eq_true, Bool.and_eq_true, hinr', Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨fun h => ⟨h.1.1, h.1.2 h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun _ => h.2.1⟩, h.2.2⟩⟩
  -- The checking loop, when the live dot is in range.
  have hloop : inr0 = true → ∃ inr need' frees' i',
      dots_apply_delta.loop1 entries size vv cloud dead inr0
          (if (fr && dotSeq live.dot - vv.getD (dotActor live.dot).toNat 0 != 1) = true then 1 else 0)
          (fr && size.count == entries.size.toUInt32) false 0 fuel =
        some (entries, vv, cloud, inr, need', frees', i') ∧
      (inr = true ↔ ∀ x, x ∈ dead.toList → (dotActor x.dot).toNat < vv.size) ∧
      (inr = true → need'.toNat = needCount vv (cloud.toList.take size.cloud.toNat)
        (deltaDots vv (cloud.toList.take size.cloud.toNat) has_live live dead.toList)) ∧
      (inr = true → (frees' = true ↔ (fr = true ∧ size.count.toNat = entries.size) ∧
        ∃ x, x ∈ dead.toList ∧ x ∈ entries.toList.take size.count.toNat)) := by
    intro h0
    obtain ⟨inr, need', frees', i', heq, h1, h2, h3⟩ := apply_loop1 entries size vv cloud dead
      (fr && size.count == entries.size.toUInt32) he hv hc (by omega) hcount hcc c.1.entries_sorted
      c.1.cloud_sorted fuel 0
      (if (fr && dotSeq live.dot - vv.getD (dotActor live.dot).toNat 0 != 1) = true then 1 else 0)
      false (by rw [hz]; omega) (by rw [hz]; omega)
    rw [hz, List.drop_zero] at h1 h2 h3
    have hneed0 : (if (fr && dotSeq live.dot - vv.getD (dotActor live.dot).toNat 0 != 1) = true
        then (1 : UInt32) else 0).toNat =
        needCount vv (cloud.toList.take size.cloud.toNat)
          (if Fresh vv (cloud.toList.take size.cloud.toNat) has_live live then [live.dot] else []) := by
      by_cases hF : Fresh vv (cloud.toList.take size.cloud.toNat) has_live live
      · rw [if_pos hF, hfr'.mpr hF, Bool.true_and]
        simp only [needCount]
        by_cases hext : dotSeq live.dot - vv.getD (dotActor live.dot).toNat 0 = 1
        · rw [if_neg (by rw [hext]; simp), if_neg (fun h => h.2 hext)]; rfl
        · rw [if_pos (bne_iff_ne.mpr hext), if_pos ⟨hF.2.2, hext⟩]; rfl
      · have hff : fr = false := Bool.eq_false_iff.mpr (fun h => hF (hfr'.mp h))
        rw [if_neg hF, hff]
        rfl
    refine ⟨inr, need', frees', i', by rw [h0]; exact heq, h1, fun hin => ?_, fun hin => ?_⟩
    · have hle : (if (fr && dotSeq live.dot - vv.getD (dotActor live.dot).toNat 0 != 1) = true
          then (1 : UInt32) else 0).toNat ≤ 1 := by split <;> decide
      rw [h2 hin (by omega), hneed0, deltaDots, needCount_append]
    · rw [h3 hin]
      simp only [Bool.false_eq_true, false_or, Bool.and_eq_true, beq_iff_eq]
      have e2 : size.count = entries.size.toUInt32 ↔ size.count.toNat = entries.size := by
        constructor
        · intro h; rw [h, size_toUInt32 entries he]
        · intro h; apply UInt32.toNat.inj; rw [size_toUInt32 entries he]; exact h
      rw [e2]
  have hsub : (cloud.size.toUInt32 - size.cloud).toNat = cloud.size - size.cloud.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, size_toUInt32 cloud hc]; exact hcc),
      size_toUInt32 cloud hc]
  refine ⟨fun hnr => ?_, fun hr hfull => ?_, fun hr hnf => ?_⟩
  · by_cases h0 : inr0 = true
    · obtain ⟨inr, need', frees', i', heq, h1, _, _⟩ := hloop h0
      have hin : inr = false := Bool.eq_false_iff.mpr (fun h => hnr ⟨hinr'.mp h0, h1.mp h⟩)
      simp only [heq, Option.bind_some, hin, Bool.not_false, ↓reduceIte]
    · have h0' : inr0 = false := Bool.eq_false_iff.mpr h0
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [h0', apply_loop1_off, Option.bind_some, Bool.not_false, ↓reduceIte]
  · obtain ⟨inr, need', frees', i', heq, h1, h2, h3⟩ := hloop (hinr'.mpr hr.1)
    have hin : inr = true := h1.mpr hr.2
    have hcond : (decide (need' > cloud.size.toUInt32 - size.cloud) ||
        fr && size.count == entries.size.toUInt32 && !frees') = true := by
      rw [Bool.or_eq_true, decide_eq_true_eq]
      rcases hfull with h | ⟨hF, hfullc, hnone⟩
      · left
        show cloud.size.toUInt32 - size.cloud < need'
        rw [UInt32.lt_iff_toNat_lt, hsub, h2 hin]; exact h
      · right
        have hfrees : frees' = false :=
          Bool.eq_false_iff.mpr (fun h => by
            obtain ⟨_, x, hx, hxL⟩ := (h3 hin).mp h
            exact hnone x hx hxL)
        rw [hfr'.mpr hF, hfrees, Bool.true_and, Bool.not_false, Bool.and_true, beq_iff_eq]
        apply UInt32.toNat.inj; rw [size_toUInt32 entries he]; exact hfullc
    simp only [heq, Option.bind_some, hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcond]
  · obtain ⟨inr, need', frees', i', heq, h1, h2, h3⟩ := hloop (hinr'.mpr hr.1)
    have hin : inr = true := h1.mpr hr.2
    have hcond : (decide (need' > cloud.size.toUInt32 - size.cloud) ||
        fr && size.count == entries.size.toUInt32 && !frees') = false := by
      rw [Bool.eq_false_iff]
      intro hb
      rw [Bool.or_eq_true, decide_eq_true_eq] at hb
      apply hnf
      rcases hb with h | h
      · left
        have h' : cloud.size.toUInt32 - size.cloud < need' := h
        rw [UInt32.lt_iff_toNat_lt, hsub, h2 hin] at h'
        exact h'
      · right
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨hfrt, hcnt⟩, hfreesf⟩ := h
        have hcn : size.count.toNat = entries.size := by rw [hcnt, size_toUInt32 entries he]
        refine ⟨hfr'.mp hfrt, hcn, fun x hx hxL => ?_⟩
        have : frees' = true := (h3 hin).mpr ⟨⟨hfrt, hcn⟩, x, hx, hxL⟩
        rw [hfreesf] at this
        cases this
    have hrest : ∀ d, d ∈ (if Fresh vv (cloud.toList.take size.cloud.toNat) has_live live
        then [live.dot] else []) → (dotActor d).toNat < vv.size := by
      intro d hd'
      by_cases hF : Fresh vv (cloud.toList.take size.cloud.toNat) has_live live
      · rw [if_pos hF] at hd'
        rw [List.mem_singleton.mp hd']; exact hF.2.1
      · rw [if_neg hF] at hd'; cases hd'
    have hneedle : size.cloud.toNat + needCount vv (cloud.toList.take size.cloud.toNat)
        (dead.toList.map (·.dot) ++
          (if Fresh vv (cloud.toList.take size.cloud.toNat) has_live live then [live.dot] else [])) ≤
        cloud.size := by
      have : ¬ cloud.size - size.cloud.toNat < needCount vv (cloud.toList.take size.cloud.toNat)
          (deltaDots vv (cloud.toList.take size.cloud.toNat) has_live live dead.toList) :=
        fun h => hnf (Or.inl h)
      rw [deltaDots, needCount_append] at this
      rw [needCount_append]
      omega
    obtain ⟨e2, v2, c2, i2, n2, k2, heq2, hes2, hcs2, hn2, hk2, hfound, hlive2, hroom2⟩ :=
      apply_loop2 dead (by omega) vv.size entries.size cloud.size he hc hv _ hrest fuel 0 entries vv
        cloud size.count size.cloud rfl rfl rfl (by rw [hz]; omega) hcount hcc c
        (by rw [hz, List.drop_zero]; exact hr.2) (by rw [hz, List.drop_zero]; exact hneedle)
        (by rw [hz]; omega)
    rw [hz, List.drop_zero] at hfound hlive2
    obtain ⟨cS2, hvsz2, hent2, hctx2⟩ := foldl_applyDead dead.toList _ c hr.2
    rw [← hlive2] at cS2 hvsz2 hent2 hctx2
    have hv2 : v2.size = vv.size := hvsz2
    simp only [heq, Option.bind_some, hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcond, heq2]
    by_cases hF : Fresh vv (cloud.toList.take size.cloud.toNat) has_live live
    · have hft : fr = true := hfr'.mpr hF
      obtain ⟨at_, hseek, hat, hbelow, habove⟩ := dots_seek_spec e2 n2 (by omega) (by omega)
        cS2.1.entries_sorted live fuel (by omega)
      have hroomE : n2.toNat < entries.size := by
        by_cases hfullc : size.count.toNat = entries.size
        · have hex : ∃ x, x ∈ dead.toList ∧ x ∈ entries.toList.take size.count.toNat := by
            apply Classical.byContradiction
            intro hne
            exact hnf (Or.inr ⟨hF, hfullc, fun x hx hxL => hne ⟨x, hx, hxL⟩⟩)
          have := hfound hex
          omega
        · omega
      obtain ⟨o1, hshift, hosz, hread⟩ := dots_shift_up_spec e2 at_ n2 (by omega) hat (by omega) fuel
        (by omega)
      have hroomC : NeedsRoom v2 (c2.toList.take k2.toNat) live.dot → k2.toNat < c2.size := by
        intro hnr
        rw [if_pos hF] at hroom2
        simp only [needCount, if_pos hnr] at hroom2
        omega
      obtain ⟨k3, c3, hadd, hcsz3, hcc3a, hcc3b, hctake3⟩ := ctx_add_room v2 c2 k2 live.dot
        (by rw [hv2]; exact hv) (by omega) (by omega)
        ⟨cS2.1.cloud_sorted, cS2.1.seqs, cS2.1.compact⟩ (by rw [hv2]; exact hF.2.1) hroomC fuel
        (by omega)
      have hk3 : k3.toNat ≤ cloud.size := by
        by_cases hnr : NeedsRoom v2 (c2.toList.take k2.toNat) live.dot
        · have := hroomC hnr; omega
        · have := hcc3b hnr; omega
      have hn1 := toNat_succ n2 (by omega)
      simp only [hft, ↓reduceIte, hseek, Option.bind_some, hshift, hadd]
      have htk := take_eq_insert e2 (o1.setIfInBounds at_.toNat live) default live at_.toNat at_.toNat
        n2.toNat (n2.toNat + 1) (Nat.le_refl _) hat (by omega)
        (by rw [Array.size_setIfInBounds, hosz]) (by omega) (by omega)
        (fun p hp => by rw [getD_set, if_neg (by omega), hread, if_neg (by omega)])
        (by rw [getD_set, if_pos ⟨rfl, by omega⟩])
        (fun p hp1 hp2 => by
          rw [getD_set, if_neg (by omega), hread, if_pos (by omega)]; congr 1; omega)
      rw [assign_live_eq _ _ _ _ _ (Nat.le_refl _) hat] at htk
      have hP : liveOf (o1.setIfInBounds at_.toNat live) (n2 + 1)
            (compactL v2 (gsetUnion (c2.toList.take k2.toNat) [live.dot])).1
            (c3.toList.take k3.toNat) =
          addDot ⟨(e2.toList.take n2.toNat).take at_.toNat ++
              live :: (e2.toList.take n2.toNat).drop at_.toNat, v2, c2.toList.take k2.toNat⟩
            live.dot := by
        simp only [liveOf, addDot, hn1, htk, hctake3]
      refine ⟨_, _, _, _, rfl, by rw [Array.size_setIfInBounds, hosz, hes2], by rw [hcsz3, hcs2],
        by show (n2 + 1).toNat ≤ _; omega, hk3, ?_⟩
      rw [hP]
      have hLold : ∀ e, e ∈ e2.toList.take n2.toNat →
          ctxHas vv (cloud.toList.take size.cloud.toNat) e.dot :=
        fun e he => (c.2 e ((hent2 e).mp he).1).2.2
      have hnc := hF.2.2
      have hseq : dotSeq live.dot ≠ 0 := by
        intro h0
        apply hnc
        left
        refine ⟨hF.2.1, ?_⟩
        rw [h0, UInt64.le_iff_toNat_le]
        exact Nat.zero_le _
      refine ⟨insert_checked _ cS2 at_.toNat live ?_ ?_ hseq (by show _ < v2.size; rw [hv2]; exact hF.2.1),
        by rw [addDot_vv_size]; exact hvsz2, fun e => ?_, fun w => ?_⟩
      · intro e he
        have he' : e ∈ e2.toList.take at_.toNat := by
          have : (e2.toList.take n2.toNat).take at_.toNat = e2.toList.take at_.toNat := by
            rw [List.take_take, Nat.min_eq_left hat]
          rw [← this]; exact he
        obtain ⟨p, hp, rfl⟩ := (mem_take_iff e2 default at_.toNat (by omega) e).mp he'
        exact hbelow p hp
      · intro e he
        have he' : e ∈ (e2.toList.drop at_.toNat).take (n2.toNat - at_.toNat) := by
          rw [← List.drop_take]; exact he
        obtain ⟨p, hp1, hp2, rfl⟩ := (mem_slice_iff e2 default at_.toNat n2.toNat (by omega) e).mp he'
        apply Classical.byContradiction
        intro hnl
        have heq' := dottedLess_total _ _ (habove p hp1 hp2) hnl
        have hold := hLold _ (List.mem_of_mem_drop he)
        rw [heq'] at hold
        exact hnc hold
      · show e ∈ (e2.toList.take n2.toNat).take at_.toNat ++
            live :: (e2.toList.take n2.toNat).drop at_.toNat ↔ _
        have hsp : e ∈ e2.toList.take n2.toNat ↔ e ∈ (e2.toList.take n2.toNat).take at_.toNat ∨
            e ∈ (e2.toList.take n2.toNat).drop at_.toNat := by
          rw [← List.mem_append, List.take_append_drop]
        have hold := hent2 e
        simp only [List.mem_append, List.mem_cons]
        grind
      · rw [addDot_has]
        have hold := hctx2 w
        constructor
        · rintro (h | h)
          · rcases hold.mp h with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨hF.1, h⟩)
        · rintro (h | h | h)
          · exact Or.inl (hold.mpr (Or.inl h))
          · exact Or.inl (hold.mpr (Or.inr h))
          · exact Or.inr h.2
    · have hff : fr = false := Bool.eq_false_iff.mpr (fun h => hF (hfr'.mp h))
      simp only [hff, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      refine ⟨_, _, _, _, rfl, hes2, hcs2, Nat.le_trans hn2 hcount, hk2,
        ⟨cS2, hvsz2, fun e => ?_, fun w => ?_⟩⟩
      · rw [hent2 e]
        exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hF)⟩
      · rw [hctx2 w]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | ⟨hl, hw⟩)
          · exact Or.inl h
          · exact Or.inr h
          · left
            rw [hw]
            apply Classical.byContradiction
            intro hnc
            exact hF ⟨hl, hr.1 hl, hnc⟩

/-! ## `dots_apply_delta` against the model -/

/-- The delta `dots_apply_delta` is given, as a state of the model
(`Delta` in `crdt_dots.oak`): the live entry, if any, and as context its
dot and the dots of the dead entries. -/
def deltaOf (has_live : Bool) (live : Dotted) (dead : List Dotted) : DotStore UInt64 where
  entries := fun e => has_live = true ∧ e = (live.key, dotOf live.dot)
  ctx := fun d => (has_live = true ∧ d = dotOf live.dot) ∨ ∃ x, x ∈ dead ∧ d = dotOf x.dot

/-- **What `dots_apply_delta` leaves is the model's join with the delta**,
for a delta whose dots name one event each: an entry of the state that
shares its dot with the live entry or with a dead entry has that entry's
key, and the live entry is not also listed dead. (The source states the
first condition; `dots_apply_delta_live_dead` and
`dots_apply_delta_two_keys` are the inputs outside these conditions on
which it differs from `dots_merge`.) -/
theorem Applied.refines {s p : DotsState} {has_live : Bool} {live : Dotted} {dead : List Dotted}
    (h : Applied s has_live live dead p)
    (hrange : has_live = true → (dotActor live.dot).toNat < s.vv.size)
    (hlive : has_live = true → ∀ e, e ∈ s.entries → e.dot = live.dot → e.key = live.key)
    (hdead : ∀ e, e ∈ s.entries → ∀ x, x ∈ dead → e.dot = x.dot → e.key = x.key)
    (hld : has_live = true → ¬ live ∈ dead) :
    dotsOf p = DotStore.join (dotsOf s) (deltaOf has_live live dead) := by
  have hmk : ∀ (x y : Dotted), x.dot = y.dot → x.key = y.key → x = y := by
    intro x y h1 h2
    cases x; cases y
    simp only [Dotted.mk.injEq]
    exact ⟨h2, h1⟩
  apply DotStore.ext
  · intro e
    simp only [dotsOf, DotStore.join, deltaOf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (h.entries x).mp hx with ⟨hxs, hxd⟩ | ⟨hF, rfl⟩
      · by_cases hD : (has_live = true ∧ dotOf x.dot = dotOf live.dot) ∨
            ∃ y, y ∈ dead ∧ dotOf x.dot = dotOf y.dot
        · rcases hD with ⟨hl, hdot⟩ | ⟨y, hy, hdot⟩
          · have hxl := hmk x live (dotOf_inj _ _ hdot) (hlive hl x hxs (dotOf_inj _ _ hdot))
            exact Or.inl ⟨⟨x, hxs, rfl⟩, hl, by rw [hxl]⟩
          · have hxy := hmk x y (dotOf_inj _ _ hdot) (hdead x hxs y hy (dotOf_inj _ _ hdot))
            exact absurd (hxy ▸ hy) hxd
        · exact Or.inr (Or.inl ⟨⟨x, hxs, rfl⟩, hD⟩)
      · refine Or.inr (Or.inr ⟨⟨hF.1, rfl⟩, ?_⟩)
        rintro ⟨w, hw, hc⟩
        rw [dotOf_inj _ _ hw] at hc
        exact hF.2.2 hc
    · rintro (⟨⟨x, hxs, rfl⟩, hl, hxe⟩ | ⟨⟨x, hxs, rfl⟩, hnD⟩ | ⟨⟨hl, rfl⟩, hnS⟩)
      · have hxl := entry_inj x live hxe
        exact ⟨x, (h.entries x).mpr (Or.inl ⟨hxs, fun hd => hld hl (hxl ▸ hd)⟩), rfl⟩
      · exact ⟨x, (h.entries x).mpr (Or.inl ⟨hxs, fun hd => hnD (Or.inr ⟨x, hd, rfl⟩)⟩), rfl⟩
      · exact ⟨live, (h.entries live).mpr (Or.inr ⟨⟨hl, hrange hl, fun hc => hnS ⟨live.dot, rfl, hc⟩⟩, rfl⟩),
          rfl⟩
  · intro d
    simp only [dotsOf, DotStore.join, deltaOf]
    constructor
    · rintro ⟨w, rfl, hw⟩
      rcases (h.ctx w).mp hw with h' | ⟨x, hx, rfl⟩ | ⟨hl, rfl⟩
      · exact Or.inl ⟨w, rfl, h'⟩
      · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inl ⟨hl, rfl⟩)
    · rintro (⟨w, rfl, hw⟩ | ⟨hl, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨w, rfl, (h.ctx w).mpr (Or.inl hw)⟩
      · exact ⟨live.dot, rfl, (h.ctx _).mpr (Or.inr (Or.inr ⟨hl, rfl⟩))⟩
      · exact ⟨x.dot, rfl, (h.ctx _).mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩))⟩

/-- **`dots_apply_delta` refines the model's delta join.** For a state
`dots_valid` accepts, a delta whose dots name actors of the vector and one
event each, and room (`¬ DeltaFull`): `Ok`, a live state that `dots_valid`
accepts again, and `DotStore.join` of the state with the delta. -/
theorem dots_apply_delta_refines (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (has_live : Bool) (live : Dotted) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32) (hd : dead.size + 1 < 2 ^ 32)
    (hcount : size.count.toNat ≤ entries.size) (hcc : size.cloud.toNat ≤ cloud.size)
    (c : DotsChecked (liveOf entries size.count vv (cloud.toList.take size.cloud.toNat)))
    (hrange : DeltaInRange vv has_live live dead.toList)
    (hroom : ¬ DeltaFull entries size vv cloud has_live live dead.toList)
    (hlive : has_live = true → ∀ e, e ∈ entries.toList.take size.count.toNat →
      e.dot = live.dot → e.key = live.key)
    (hdead : ∀ e, e ∈ entries.toList.take size.count.toNat → ∀ x, x ∈ dead.toList →
      e.dot = x.dot → e.key = x.key)
    (hld : has_live = true → ¬ live ∈ dead.toList)
    (fuel : Nat) (hf : dead.size + entries.size + cloud.size + 3 < fuel) :
    ∃ sz out out_vv out_cloud,
      dots_apply_delta entries size vv cloud has_live live dead fuel =
        some (.Ok sz, out, out_vv, out_cloud) ∧
      out.size = entries.size ∧ out_cloud.size = cloud.size ∧ out_vv.size = vv.size ∧
      sz.count.toNat ≤ entries.size ∧ sz.cloud.toNat ≤ cloud.size ∧
      DotsChecked (liveOf out sz.count out_vv (out_cloud.toList.take sz.cloud.toNat)) ∧
      dotsOf (liveOf out sz.count out_vv (out_cloud.toList.take sz.cloud.toNat)) =
        DotStore.join (dotsOf (liveOf entries size.count vv (cloud.toList.take size.cloud.toNat)))
          (deltaOf has_live live dead.toList) := by
  obtain ⟨sz, out, out_vv, out_cloud, heq, h1, h2, h3, h4, hA⟩ :=
    (dots_apply_delta_spec entries size vv cloud has_live live dead he hc hd hcount hcc c fuel hf).2.2
      hrange hroom
  exact ⟨sz, out, out_vv, out_cloud, heq, h1, h2, hA.vv_size, h3, h4, hA.checked,
    hA.refines hrange.1 hlive hdead hld⟩

/-! ## A live dot the context already covers -/

theorem ctx_contains_span_covered (vv cloud : Array UInt64) (count : UInt32) (w : UInt64)
    (fuel : Nat) (hv : vv.size < 2 ^ 32) (ha : (dotActor w).toNat < vv.size)
    (hs : dotSeq w ≤ vv.getD (dotActor w).toNat 0) :
    ctx_contains_span vv cloud count w fuel = some (true, vv, cloud) := by
  have hb : (decide (dotActor w < vv.size.toUInt32) &&
      decide (dotSeq w ≤ vv.getD (dotActor w).toNat 0)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, lt_size_iff vv hv]; exact ⟨ha, hs⟩
  unfold ctx_contains_span
  simp only [dot_actor_eq, dot_seq_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hb,
    ↓reduceIte]

/-- **A live entry whose dot the vector covers is not inserted; the dead
dots are still applied.** For every input and fuel: with the live dot's
actor in the vector and its sequence number at most the actor's vector
word, `dots_apply_delta` does what it does without a live entry. -/
theorem dots_apply_delta_covered (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (live : Dotted) (dead : Array Dotted) (fuel : Nat) (hv : vv.size < 2 ^ 32)
    (ha : (dotActor live.dot).toNat < vv.size)
    (hs : dotSeq live.dot ≤ vv.getD (dotActor live.dot).toNat 0) :
    dots_apply_delta entries size vv cloud true live dead fuel =
      dots_apply_delta entries size vv cloud false live dead fuel := by
  unfold dots_apply_delta
  simp only [dot_actor_eq, dot_seq_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    ctx_contains_span_covered vv cloud size.cloud live.dot fuel hv ha hs,
    decide_eq_true ((lt_size_iff vv hv _).mpr ha), Bool.not_true, Bool.not_false, Bool.and_self,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- **A live dot with sequence number 0 is never inserted**: the context
of every state covers it. With its actor in the vector, the live entry is
ignored and the dead dots are applied; with its actor outside the vector
the call is refused (`dots_apply_delta_spec`). -/
theorem dots_apply_delta_seq_zero (entries : Array Dotted) (size : DotSize) (vv cloud : Array UInt64)
    (live : Dotted) (dead : Array Dotted) (fuel : Nat) (hv : vv.size < 2 ^ 32)
    (ha : (dotActor live.dot).toNat < vv.size) (h0 : dotSeq live.dot = 0) :
    dots_apply_delta entries size vv cloud true live dead fuel =
      dots_apply_delta entries size vv cloud false live dead fuel :=
  dots_apply_delta_covered entries size vv cloud live dead fuel hv ha (by
    rw [h0, UInt64.le_iff_toNat_le]; exact Nat.zero_le _)

/-! ## Deltas outside the conditions -/

/-- **A delta that lists its live entry as dead**: `dots_apply_delta`
removes the entry and does not insert it again, where the reference join
`dots_merge` with the delta as a state keeps it. The state holds
`(7, (0, 1))`; the delta has that entry as live and as dead. No mutator
produces such a delta (the live dot of a mutator is new, its dead entries
are not). The cloud storage here is empty, so both calls of `ctx_add` run
with `count = cloud.size`: `ctx_add` is given room only for a dot that
takes a cloud word (`ctx_add_room`), not `count < cloud.size` always. -/
theorem dots_apply_delta_live_dead :
    dots_apply_delta #[⟨7, 1⟩] ⟨1, 0⟩ #[1] #[] true ⟨7, 1⟩ #[⟨7, 1⟩] 20 =
      some (.Ok ⟨0, 0⟩, #[⟨7, 1⟩], #[1], #[]) ∧
    dots_merge #[default] #[0] #[] #[⟨7, 1⟩] #[1] #[] #[⟨7, 1⟩] #[1] #[] 20 =
      some (.Ok ⟨1, 0⟩, #[⟨7, 1⟩], #[1], #[]) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **A dead entry under another key than the state's entry of that dot**:
`dots_apply_delta` keeps the state's entry `(8, (0, 1))` when the delta
lists `(7, (0, 1))` as dead, where `dots_merge` with the delta as a state
(no entries, the dot in its context) removes it. This is the case the
source excludes: a correct delta never lists one dot under two keys. -/
theorem dots_apply_delta_two_keys :
    dots_apply_delta #[⟨8, 1⟩] ⟨1, 0⟩ #[1] #[] false default #[⟨7, 1⟩] 20 =
      some (.Ok ⟨1, 0⟩, #[⟨8, 1⟩], #[1], #[]) ∧
    dots_merge #[default] #[0] #[] #[⟨8, 1⟩] #[1] #[] #[] #[1] #[] 20 =
      some (.Ok ⟨0, 0⟩, #[default], #[1], #[]) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-! ## The delta-mutator law over the extraction -/

/-- A dot names one event: it is attached to one key (`DotStore.Valid`'s
`functional`). `dots_valid` does not check this. -/
def DotsFunctional (s : DotsState) : Prop :=
  ∀ e e', e ∈ s.entries → e' ∈ s.entries → e.dot = e'.dot → e.key = e'.key

/-- A checked state in which a dot names one event denotes a valid state
of the model. -/
theorem dotsOf_valid (s : DotsState) (c : DotsChecked s) (hfun : DotsFunctional s) :
    (dotsOf s).Valid where
  observed := by
    rintro e ⟨x, hx, rfl⟩
    exact (dotsOf_ctx s x.dot).mpr (c.2 x hx).2.2
  functional := by
    rintro k₁ k₂ d ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩
    have h1 : x.key = k₁ := congrArg Prod.fst hxe
    have h2 : y.key = k₂ := congrArg Prod.fst hye
    have hd : dotOf x.dot = dotOf y.dot :=
      (congrArg Prod.snd hxe).trans (congrArg Prod.snd hye).symm
    rw [← h1, ← h2]
    exact hfun x y hx hy (dotOf_inj _ _ hd)

theorem needCount_zero (vv : Array UInt64) (cl : List UInt64) : ∀ (ds : List UInt64),
    (∀ d, d ∈ ds → ¬ NeedsRoom vv cl d) → needCount vv cl ds = 0 := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons d ds ih =>
    intro h
    rw [needCount, if_neg (h d List.mem_cons_self),
      ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd'))]

/-- The dots of the removed range are the dots of the dropped entries. -/
theorem removed_ctx (s : DotsState) (lo hi : Nat) (drop : UInt64 → Prop) (hlo : lo ≤ hi)
    (hkeep₁ : ∀ e, e ∈ s.entries.take lo → ¬ drop e.key)
    (hdrop : ∀ e, e ∈ (s.entries.drop lo).take (hi - lo) → drop e.key)
    (hkeep₂ : ∀ e, e ∈ s.entries.drop hi → ¬ drop e.key) (d : Dot) :
    (∃ x, x ∈ (s.entries.drop lo).take (hi - lo) ∧ d = dotOf x.dot) ↔
      ∃ k, drop k ∧ (dotsOf s).entries (k, d) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.key, hdrop x hx, x, List.mem_of_mem_drop (List.mem_of_mem_take hx), rfl⟩
  · rintro ⟨k, hk, x, hx, hxe⟩
    have h1 : x.key = k := congrArg Prod.fst hxe
    have h2 : dotOf x.dot = d := congrArg Prod.snd hxe
    rcases mem_three s.entries lo hi hlo x hx with h | h | h
    · exact absurd (h1 ▸ hk) (hkeep₁ x h)
    · exact ⟨x, h, h2.symm⟩
    · exact absurd (h1 ▸ hk) (hkeep₂ x h)

/-- The removed range of the live prefix, from the storage. -/
theorem removed_eq (l : List Dotted) (lo hi n : Nat) (hhi : hi ≤ n) :
    (l.drop lo).take (hi - lo) = ((l.take n).drop lo).take (hi - lo) := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- **The delta-mutator law for `dots_assign`, over the extraction.** Under
the hypotheses of `dots_assign_refines` with `record` set, a state in which
a dot names one event, and a range of fewer than `2 ^ 32 - 1` entries:
`dots_assign` returns `Ok` with a delta, and `dots_apply_delta` applied to
the state `dots_assign` started from, with that delta's live entry and the
entries `dots_assign` recorded in `dead` (as the span `dv`), returns `Ok`
and leaves the same live state as `dots_assign`: the same entries, the same
vector and the same cloud. -/
theorem dots_assign_eq_apply_delta (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (actor : UInt32) (key : UInt64) (lo hi : UInt32) (dead : Array Dotted)
    (drop : UInt64 → Prop)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ count.toNat) (hcount : count.toNat ≤ entries.size)
    (hcc : cc.toNat ≤ cloud.size) (hrange : hi.toNat - lo.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hroom : ¬ AssignFull entries dead count lo hi true)
    (hbelow : ∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat →
      dottedLess e ⟨key, nextDot vv actor⟩ = true)
    (habove : ∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat →
      dottedLess ⟨key, nextDot vv actor⟩ e = true)
    (hkeep₁ : ∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → ¬ drop e.key)
    (hdrop : ∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
      drop e.key)
    (hkeep₂ : ∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → ¬ drop e.key)
    (hcloud : ∀ d, d ∈ cloud.toList.take cc.toNat → dotActor d ≠ actor)
    (fuel : Nat) (hf : hi.toNat - lo.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ out out_dead,
      dots_assign entries count vv actor key lo hi dead true fuel =
        some (.Ok ⟨count + 1 - (hi - lo), ⟨key, nextDot vv actor⟩, true, hi - lo⟩,
          out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
      ∀ dv : Array Dotted, dv.toList = out_dead.toList.take (hi.toNat - lo.toNat) →
        ∃ sz out₂ vv₂ cloud₂,
          dots_apply_delta entries ⟨count, cc⟩ vv cloud true ⟨key, nextDot vv actor⟩ dv fuel =
            some (.Ok sz, out₂, vv₂, cloud₂) ∧
          liveOf out₂ sz.count vv₂ (cloud₂.toList.take sz.cloud.toNat) =
            liveOf out (count + 1 - (hi - lo))
              (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1))
              (cloud.toList.take cc.toNat) := by
  have hact : actor.toNat < 65536 := Nat.lt_of_lt_of_le ha c.1.actors
  have hvs : vv.size < 2 ^ 32 := Nat.lt_of_le_of_lt c.1.actors (by omega)
  obtain ⟨hA, _, hS⟩ := nextDot_fields vv actor hact hv
  obtain ⟨out, out_dead, heq, _, _, hosz, _, _, _, hdt, _⟩ :=
    (dots_assign_spec entries count vv actor key lo hi dead true he hvs hd hlo hhi hcount fuel
      (by omega)).2.2.2 ha hact hv hroom
  obtain ⟨out', out_dead', heq', _, _, hlive, hchk, hmodel, hfresh⟩ :=
    dots_assign_refines entries count vv (cloud.toList.take cc.toNat) actor key lo hi dead true drop he
      hd hlo hhi hcount c ha hv hroom hbelow habove hkeep₁ hdrop hkeep₂ hcloud fuel (by omega)
  rw [heq] at heq'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at heq'
  rw [← heq'.1] at hlive
  refine ⟨out, out_dead, heq, fun dv hdv => ?_⟩
  have hR : dv.toList = ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) := by
    rw [hdv, (hdt rfl).1, removed_eq _ _ _ count.toNat hhi]
  have hRsub : ∀ x, x ∈ dv.toList → x ∈ entries.toList.take count.toNat :=
    fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take (hR ▸ hx))
  have hdvsz : dv.size = hi.toNat - lo.toNat := by
    have := congrArg List.length hR
    simp at this; omega
  have hnotctx : ¬ ctxHas vv (cloud.toList.take cc.toNat) (nextDot vv actor) :=
    fun h => hfresh ((dotsOf_ctx _ _).mpr h)
  have hlivenot : ∀ e, e ∈ entries.toList.take count.toNat → e.dot ≠ nextDot vv actor :=
    fun e he h => hnotctx (h ▸ (c.2 e he).2.2)
  have hF : Fresh vv (cloud.toList.take cc.toNat) true ⟨key, nextDot vv actor⟩ :=
    ⟨rfl, by show (dotActor (nextDot vv actor)).toNat < _; rw [hA]; exact ha, hnotctx⟩
  have hext : dotSeq (nextDot vv actor) - vv.getD (dotActor (nextDot vv actor)).toNat 0 = 1 := by
    rw [hA]
    exact (extends_iff _ _ (by rw [UInt64.le_iff_toNat_le, hS]; omega)).mpr hS
  obtain ⟨sz, out₂, vv₂, cloud₂, heq₂, _, _, hvsz₂, _, _, hchk₂, hmodel₂⟩ :=
    dots_apply_delta_refines entries ⟨count, cc⟩ vv cloud true ⟨key, nextDot vv actor⟩ dv he hc
      (by omega) hcount hcc c
      ⟨fun _ => hF.2.1, fun x hx => (c.2 x (hRsub x hx)).2.1⟩
      (by
        rintro (h | ⟨_, hfull, hnone⟩)
        · rw [needCount_zero] at h
          · exact absurd h (Nat.not_lt_zero _)
          · intro d hd' hn
            simp only [deltaDots, if_pos hF, List.cons_append, List.nil_append, List.mem_cons,
              List.mem_map] at hd'
            rcases hd' with rfl | ⟨x, hx, rfl⟩
            · exact hn.2 hext
            · exact hn.1 (c.2 x (hRsub x hx)).2.2
        · have hne : lo.toNat < hi.toNat := by
            apply Nat.lt_of_not_le
            intro hle
            exact hroom (Or.inl ⟨by omega, hfull⟩)
          cases hdl : dv.toList with
          | nil =>
            have hlen : dv.toList.length = 0 := by rw [hdl]; rfl
            rw [Array.length_toList] at hlen
            omega
          | cons x _ =>
            have hx : x ∈ dv.toList := by rw [hdl]; exact List.mem_cons_self
            exact hnone x hx (hRsub x hx))
      (fun _ e he h => absurd h (hlivenot e he))
      (fun e he x hx h => hfun e x he (hRsub x hx) h)
      (fun _ hin => hlivenot _ (hRsub _ hin) rfl)
      fuel (by omega)
  refine ⟨sz, out₂, vv₂, cloud₂, heq₂, ?_⟩
  rw [hlive]
  apply dotsOf_inj _ _ hchk₂.1 hchk.1
  · rw [hvsz₂]; simp [assignState]
  · rw [hmodel₂, hmodel, ← DotStore.assign_eq_join_delta _ (dotsOf_valid _ c hfun) drop key _ hfresh]
    congr 1
    apply DotStore.ext
    · intro e
      simp only [deltaOf, DotStore.assignDelta, true_and]
    · intro d
      simp only [deltaOf, DotStore.assignDelta, true_and]
      rw [hR]
      exact or_congr Iff.rfl (removed_ctx (liveOf entries count vv (cloud.toList.take cc.toNat))
        lo.toNat hi.toNat drop hlo hkeep₁ hdrop hkeep₂ d)

/-- **The delta-mutator law for `dots_clear`, over the extraction.** Under
the hypotheses of `dots_clear_refines` with `record` set, a state in which
a dot names one event, and a range of fewer than `2 ^ 32 - 1` entries:
`dots_apply_delta` applied to the state `dots_clear` started from, without
a live entry and with the entries `dots_clear` recorded in `dead`, returns
`Ok` and leaves the same live state as `dots_clear`. -/
theorem dots_clear_eq_apply_delta (entries : Array Dotted) (count : UInt32) (vv cloud : Array UInt64)
    (cc : UInt32) (lo hi : UInt32) (dead : Array Dotted) (drop : UInt64 → Prop)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ count.toNat) (hcount : count.toNat ≤ entries.size)
    (hcc : cc.toNat ≤ cloud.size) (hrange : hi.toNat - lo.toNat + 1 < 2 ^ 32)
    (c : DotsChecked (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hfun : DotsFunctional (liveOf entries count vv (cloud.toList.take cc.toNat)))
    (hroom : ¬ dead.size < hi.toNat - lo.toNat)
    (hkeep₁ : ∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → ¬ drop e.key)
    (hdrop : ∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
      drop e.key)
    (hkeep₂ : ∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → ¬ drop e.key)
    (live : Dotted) (fuel : Nat) (hf : hi.toNat - lo.toNat + entries.size + cloud.size + 3 < fuel) :
    ∃ out out_dead,
      dots_clear entries count lo hi dead true fuel =
        some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, hi - lo⟩, out, out_dead) ∧
      ∀ dv : Array Dotted, dv.toList = out_dead.toList.take (hi.toNat - lo.toNat) →
        ∃ sz out₂ vv₂ cloud₂,
          dots_apply_delta entries ⟨count, cc⟩ vv cloud false live dv fuel =
            some (.Ok sz, out₂, vv₂, cloud₂) ∧
          liveOf out₂ sz.count vv₂ (cloud₂.toList.take sz.cloud.toNat) =
            liveOf out (count - (hi - lo)) vv (cloud.toList.take cc.toNat) := by
  have hroom' : ¬ (true = true ∧ dead.size < hi.toNat - lo.toNat) := fun h => hroom h.2
  obtain ⟨out, out_dead, heq, _, _, hosz, _, _, _, hdt, _⟩ :=
    (dots_clear_spec entries count lo hi dead true he hd hlo hhi hcount fuel (by omega)).2 hroom'
  obtain ⟨out', out_dead', heq', _, _, hlive, hchk, hmodel⟩ :=
    dots_clear_refines entries count vv (cloud.toList.take cc.toNat) lo hi dead true drop he hd hlo hhi
      hcount c hroom' hkeep₁ hdrop hkeep₂ fuel (by omega)
  rw [heq] at heq'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at heq'
  rw [← heq'.1] at hlive
  refine ⟨out, out_dead, heq, fun dv hdv => ?_⟩
  have hR : dv.toList = ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) := by
    rw [hdv, (hdt rfl).1, removed_eq _ _ _ count.toNat hhi]
  have hRsub : ∀ x, x ∈ dv.toList → x ∈ entries.toList.take count.toNat :=
    fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take (hR ▸ hx))
  have hdvsz : dv.size = hi.toNat - lo.toNat := by
    have := congrArg List.length hR
    simp at this; omega
  have hnF : ¬ Fresh vv (cloud.toList.take cc.toNat) false live := fun h => by cases h.1
  obtain ⟨sz, out₂, vv₂, cloud₂, heq₂, _, _, hvsz₂, _, _, hchk₂, hmodel₂⟩ :=
    dots_apply_delta_refines entries ⟨count, cc⟩ vv cloud false live dv he hc (by omega) hcount hcc c
      ⟨fun h => Bool.noConfusion h, fun x hx => (c.2 x (hRsub x hx)).2.1⟩
      (by
        rintro (h | ⟨hF, _, _⟩)
        · rw [needCount_zero] at h
          · exact absurd h (Nat.not_lt_zero _)
          · intro d hd' hn
            simp only [deltaDots, if_neg hnF, List.nil_append, List.mem_map] at hd'
            obtain ⟨x, hx, rfl⟩ := hd'
            exact hn.1 (c.2 x (hRsub x hx)).2.2
        · exact hnF hF)
      (fun h => Bool.noConfusion h)
      (fun e he x hx h => hfun e x he (hRsub x hx) h)
      (fun h => Bool.noConfusion h)
      fuel (by omega)
  refine ⟨sz, out₂, vv₂, cloud₂, heq₂, ?_⟩
  rw [hlive]
  apply dotsOf_inj _ _ hchk₂.1 hchk.1
  · rw [hvsz₂]; rfl
  · rw [hmodel₂, hmodel, ← DotStore.clear_eq_join_delta _ (dotsOf_valid _ c hfun) drop]
    congr 1
    apply DotStore.ext
    · intro e
      simp only [deltaOf, DotStore.clearDelta, Bool.false_eq_true, false_and]
    · intro d
      simp only [deltaOf, DotStore.clearDelta, Bool.false_eq_true, false_and, false_or]
      rw [hR]
      exact removed_ctx (liveOf entries count vv (cloud.toList.take cc.toNat)) lo.toNat hi.toNat drop
        hlo hkeep₁ hdrop hkeep₂ d

/-! ## The range searches of the wrappers -/

/-- The binary search of `dots_lower` over a prefix whose keys do not
decrease. -/
theorem dots_lower_loop (entries : Array Dotted) (n : Nat)
    (hs : ∀ p q, p < q → q < n → (entries.getD p default).key ≤ (entries.getD q default).key)
    (key : UInt64) (fuel : Nat) :
    ∀ (lo hi : UInt32), lo.toNat ≤ hi.toNat → hi.toNat ≤ n →
    (∀ p, p < lo.toNat → (entries.getD p default).key < key) →
    (∀ p, hi.toNat ≤ p → p < n → ¬ (entries.getD p default).key < key) →
    hi.toNat - lo.toNat < fuel →
    ∃ lo' hi', dots_lower.loop1 entries key lo hi fuel = some (lo', hi') ∧ lo'.toNat ≤ n ∧
      (∀ p, p < lo'.toNat → (entries.getD p default).key < key) ∧
      (∀ p, lo'.toNat ≤ p → p < n → ¬ (entries.getD p default).key < key) := by
  induction fuel with
  | zero => intro lo hi _ _ _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hle hhi hbelow habove hf
    unfold dots_lower.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hc : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte, Option.bind_eq_bind]
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub, show (2 : UInt32).toNat = 2 by decide]
        exact Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)
      have hm1 : lo.toNat ≤ (lo + (hi - lo) / 2).toNat := by omega
      have hm2 : (lo + (hi - lo) / 2).toNat < hi.toNat := by omega
      by_cases hk : (entries.getD (lo + (hi - lo) / 2).toNat default).key < key
      · simp only [decide_eq_true hk, ↓reduceIte, Option.pure_def, Option.bind_some]
        have hs1 := toNat_succ (lo + (hi - lo) / 2) (by have := hi.toNat_lt; omega)
        refine ih _ _ (by omega) hhi ?_ habove (by omega)
        intro p hp
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact UInt64.lt_of_le_of_lt (hs p _ (by omega) (by omega)) hk
      · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
          Option.bind_some]
        refine ih _ _ hm1 (by omega) hbelow ?_ (by omega)
        intro p hp hps
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact fun h => hk (UInt64.lt_of_le_of_lt (hs _ p (by omega) hps) h)
    · have hc : decide (lo < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lo, hi, rfl, by omega, hbelow, ?_⟩
      intro p hp hps
      exact habove p (by omega) hps

/-- The scan of `dots_upper`: it stops at the first entry from `hi` on
whose key is not `key`. -/
theorem dots_upper_loop (entries : Array Dotted) (count : UInt32) (key : UInt64) (fuel : Nat) :
    ∀ (hi : UInt32), hi.toNat ≤ count.toNat → count.toNat - hi.toNat < fuel →
    ∃ hi', dots_upper.loop1 entries count key hi fuel = some hi' ∧ hi.toNat ≤ hi'.toNat ∧
      hi'.toNat ≤ count.toNat ∧
      (∀ p, hi.toNat ≤ p → p < hi'.toNat → (entries.getD p default).key = key) ∧
      (hi'.toNat < count.toNat → (entries.getD hi'.toNat default).key ≠ key) := by
  induction fuel with
  | zero => intro hi _ hf; omega
  | succ fuel ih =>
    intro hi hle hf
    unfold dots_upper.loop1
    by_cases hc : hi.toNat < count.toNat ∧ (entries.getD hi.toNat default).key = key
    · have hb : (decide (hi < count) && ((entries.getD hi.toNat default).key == key)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt32.lt_iff_toNat_lt]; exact hc
      simp only [hb, ↓reduceIte]
      have h1 := toNat_succ hi (by have := count.toNat_lt; omega)
      obtain ⟨hi', heq, h2, h3, h4, h5⟩ := ih (hi + 1) (by omega) (by omega)
      refine ⟨hi', heq, by omega, h3, fun p hp1 hp2 => ?_, h5⟩
      by_cases hp : p = hi.toNat
      · rw [hp]; exact hc.2
      · exact h4 p (by omega) hp2
    · have hb : (decide (hi < count) && ((entries.getD hi.toNat default).key == key)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt32.lt_iff_toNat_lt] at h
        exact hc h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hi, rfl, Nat.le_refl _, hle, fun p hp1 hp2 => by omega, fun h hk => hc ⟨h, hk⟩⟩

/-- **The range of a key**: `dots_lower` and `dots_upper` return the range
`[lo, hi)` of the live entries with key `key` in a sorted store; the
entries below it have smaller keys and the entries from `hi` on greater
ones. Neither search writes. -/
theorem key_range (entries : Array Dotted) (count : UInt32) (key : UInt64)
    (hcount : count.toNat ≤ entries.size) (hs : EntriesSorted (entries.toList.take count.toNat))
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, dots_lower entries count key fuel = some (lo, entries) ∧
      dots_upper entries count lo key fuel = some (hi, entries) ∧
      lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → e.key < key) ∧
      (∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
        e.key = key) ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → key < e.key) := by
  have hsorted := take_pairwise_getD _ entries default count.toNat hcount hs
  have hmono : ∀ p q, p < q → q < count.toNat →
      (entries.getD p default).key ≤ (entries.getD q default).key := by
    intro p q hpq hq
    have := (dottedLess_iff _ _).mp (hsorted p q hpq hq)
    rw [UInt64.le_iff_toNat_le]; omega
  obtain ⟨lo, hi0, hlow, hlo, hbelow, habove⟩ := dots_lower_loop entries count.toNat hmono key fuel 0
    count (by simp) (Nat.le_refl _) (by simp) (by intro p hp hps; omega) (by simp; omega)
  obtain ⟨hi, hup, h1, h2, h3, h4⟩ := dots_upper_loop entries count key fuel lo hlo (by omega)
  refine ⟨lo, hi, ?_, ?_, h1, h2, ?_, ?_, ?_⟩
  · unfold dots_lower
    simp only [Option.bind_eq_bind, hlow, Option.bind_some]
    rfl
  · unfold dots_upper
    simp only [Option.bind_eq_bind, hup, Option.bind_some]
    rfl
  · intro e he
    rw [List.take_take, Nat.min_eq_left hlo] at he
    obtain ⟨p, hp, rfl⟩ := (mem_take_iff entries default lo.toNat (by omega) e).mp he
    exact hbelow p hp
  · intro e he
    rw [← removed_eq _ _ _ count.toNat h2] at he
    obtain ⟨p, hp1, hp2, rfl⟩ := (mem_slice_iff entries default lo.toNat hi.toNat (by omega) e).mp he
    exact h3 p hp1 hp2
  · intro e he
    rw [List.drop_take] at he
    obtain ⟨p, hp1, hp2, rfl⟩ :=
      (mem_slice_iff entries default hi.toNat count.toNat hcount e).mp he
    have hhi : hi.toNat < count.toNat := by omega
    have hne := h4 hhi
    have hge := habove hi.toNat h1 hhi
    have hle : (entries.getD hi.toNat default).key ≤ (entries.getD p default).key := by
      by_cases hph : p = hi.toNat
      · rw [hph]; exact UInt64.le_refl _
      · exact hmono _ _ (by omega) hp2
    rw [UInt64.lt_iff_toNat_lt] at hge ⊢
    rw [UInt64.le_iff_toNat_le] at hle
    have : (entries.getD hi.toNat default).key.toNat ≠ key.toNat := fun h => hne (UInt64.toNat.inj h)
    omega

/-! ## The public wrappers that are one `dots_assign` or `dots_clear`

Direct compositions — a shape check, range searches that do not write, and
one call of `dots_assign` or `dots_clear`: `mvreg_write_delta`,
`mvreg_write`; `awset_add_delta`, `awset_add`, `awset_remove_delta`,
`awset_remove`; the flags, which are `mvreg_write` and `awset_remove` at
key 0; `ormap_set_add_delta`, `ormap_set_add`, `ormap_set_remove_delta`,
`ormap_set_remove`, which are the `awset` functions at the packed key;
`rwset_event` and its four wrappers (`dots_lower` and two `dots_upper`);
`ormap_put_event` and its two wrappers and `ormap_remove_delta`,
`ormap_remove` (`ormap_span`). Corollaries are stated here for the
register, the add-wins set, the flags and the set-valued map; those of the
remove-wins set and of `ormap_put` and `ormap_remove` need the key packing
and are not stated.

Not a direct composition: `ormap_counter_event` (and its two wrappers),
which searches the key's range for the actor's entry and then calls either
`dots_assign` once, or `dots_clear` and then `dots_assign` on the
intermediate state, and returns a delta it assembles itself. -/

theorem shape_ok (entries : Array Dotted) (count : UInt32) (he : entries.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) : decide (count > entries.size.toUInt32) = false := by
  apply decide_eq_false
  show ¬ entries.size.toUInt32 < count
  rw [UInt32.lt_iff_toNat_lt, size_toUInt32 entries he]; omega

theorem take_drop_self (entries : Array Dotted) (n : Nat) :
    (entries.toList.take n).drop n = [] := by
  rw [List.drop_eq_nil_iff, List.length_take]
  exact Nat.min_le_left _ _

/-- **`mvreg_write_delta` is `assign` dropping every sibling.** On a state
`dots_valid` accepts, with the hypotheses of `dots_assign_refines` for the
range `[0, count)`: `Ok`, and the state after denotes
`DotStore.assign … (fun _ => True)` (the write of `register_write`). -/
theorem mvreg_write_delta_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (value : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hroom : ¬ AssignFull entries dead count 0 count true)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ out out_dead,
      mvreg_write_delta entries count vv actor value dead fuel =
        some (.Ok ⟨count + 1 - (count - 0), ⟨value, nextDot vv actor⟩, true, count - 0⟩,
          out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
      liveOf out (count + 1 - (count - 0)) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
        assignState (liveOf entries count vv cl) (0 : UInt32).toNat count.toNat actor value ∧
      DotsChecked (assignState (liveOf entries count vv cl) (0 : UInt32).toNat count.toNat actor value) ∧
      dotsOf (assignState (liveOf entries count vv cl) (0 : UInt32).toNat count.toNat actor value) =
        DotStore.assign (dotsOf (liveOf entries count vv cl)) (fun _ => True) value
          (dotOf (nextDot vv actor)) := by
  have hz : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ :=
    dots_assign_refines entries count vv cl actor value 0 count dead true (fun _ => True) he hd
      (by rw [hz]; omega) (Nat.le_refl _) hcount c ha hv hroom
      (fun e h => by rw [hz, List.take_zero] at h; cases h)
      (fun e h => by rw [take_drop_self] at h; cases h)
      (fun e h => by rw [hz, List.take_zero] at h; cases h)
      (fun _ _ => trivial)
      (fun e h => by rw [take_drop_self] at h; cases h)
      hcloud fuel hf
  unfold mvreg_write_delta
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    heq, Option.bind_some, Option.pure_def]
  exact ⟨out, out_dead, rfl, hlive, hchk, hmodel⟩

/-- **`mvreg_write`**, the form without a delta: the same state, and the
new count as the result. -/
theorem mvreg_write_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (value : UInt64)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hroom : ¬ AssignFull entries (Array.replicate 1 default) count 0 count false)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ out,
      mvreg_write entries count vv actor value fuel =
        some (.Ok (count + 1 - (count - 0)), out,
          vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) ∧
      liveOf out (count + 1 - (count - 0)) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
        assignState (liveOf entries count vv cl) (0 : UInt32).toNat count.toNat actor value ∧
      DotsChecked (assignState (liveOf entries count vv cl) (0 : UInt32).toNat count.toNat actor value) ∧
      dotsOf (assignState (liveOf entries count vv cl) (0 : UInt32).toNat count.toNat actor value) =
        DotStore.assign (dotsOf (liveOf entries count vv cl)) (fun _ => True) value
          (dotOf (nextDot vv actor)) := by
  have hz : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ :=
    dots_assign_refines entries count vv cl actor value 0 count (Array.replicate 1 default) false
      (fun _ => True) he (by simp) (by rw [hz]; omega) (Nat.le_refl _) hcount c ha hv hroom
      (fun e h => by rw [hz, List.take_zero] at h; cases h)
      (fun e h => by rw [take_drop_self] at h; cases h)
      (fun e h => by rw [hz, List.take_zero] at h; cases h)
      (fun _ _ => trivial)
      (fun e h => by rw [take_drop_self] at h; cases h)
      hcloud fuel hf
  unfold mvreg_write
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    heq, Option.bind_some, Option.pure_def, delta_count]
  exact ⟨out, rfl, hlive, hchk, hmodel⟩

/-- **`awset_add_delta` is the model's `add`.** On a state `dots_valid`
accepts, the searches return the range `[lo, hi)` of the entries of `key`;
with room, an actor of the vector with a sequence number left and a cloud
without a dot of `actor`: `Ok`, and the state after denotes
`DotStore.add`. -/
theorem awset_add_delta_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (key : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → e.key < key) ∧
      (∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
        e.key = key) ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → key < e.key) ∧
      (¬ AssignFull entries dead count lo hi true →
        ∃ out out_dead,
          awset_add_delta entries count vv actor key dead fuel =
            some (.Ok ⟨count + 1 - (hi - lo), ⟨key, nextDot vv actor⟩, true, hi - lo⟩,
              out, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), out_dead) ∧
          liveOf out (count + 1 - (hi - lo)) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key ∧
          DotsChecked (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key) ∧
          dotsOf (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key) =
            DotStore.add (dotsOf (liveOf entries count vv cl)) key (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hlow, hup, h1, h2, r1, r2, r3⟩ := key_range entries count key hcount
    c.1.entries_sorted fuel hf
  refine ⟨lo, hi, h1, h2, r1, r2, r3, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ :=
    dots_assign_refines entries count vv cl actor key lo hi dead true (· = key) he hd h1 h2 hcount c ha
      hv hroom
      (fun e h => (dottedLess_iff _ _).mpr (Or.inl (UInt64.lt_iff_toNat_lt.mp (r1 e h))))
      (fun e h => (dottedLess_iff _ _).mpr (Or.inl (UInt64.lt_iff_toNat_lt.mp (r3 e h))))
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r1 e h)) r2
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r3 e h)) hcloud fuel hf
  unfold awset_add_delta
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hlow, hup, heq, Option.bind_some, Option.pure_def]
  exact ⟨out, out_dead, rfl, hlive, hchk, hmodel⟩

/-- **`awset_add`**, the form without a delta. -/
theorem awset_add_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (actor : UInt32) (key : UInt64)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl))
    (ha : actor.toNat < vv.size) (hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hcloud : ∀ d, d ∈ cl → dotActor d ≠ actor) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → e.key < key) ∧
      (∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
        e.key = key) ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → key < e.key) ∧
      (¬ AssignFull entries (Array.replicate 1 default) count lo hi false →
        ∃ out,
          awset_add entries count vv actor key fuel =
            some (.Ok (count + 1 - (hi - lo)), out,
              vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) ∧
          liveOf out (count + 1 - (hi - lo)) (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) cl =
            assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key ∧
          DotsChecked (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key) ∧
          dotsOf (assignState (liveOf entries count vv cl) lo.toNat hi.toNat actor key) =
            DotStore.add (dotsOf (liveOf entries count vv cl)) key (dotOf (nextDot vv actor))) := by
  obtain ⟨lo, hi, hlow, hup, h1, h2, r1, r2, r3⟩ := key_range entries count key hcount
    c.1.entries_sorted fuel hf
  refine ⟨lo, hi, h1, h2, r1, r2, r3, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel, _⟩ :=
    dots_assign_refines entries count vv cl actor key lo hi (Array.replicate 1 default) false
      (· = key) he (by simp) h1 h2 hcount c ha hv hroom
      (fun e h => (dottedLess_iff _ _).mpr (Or.inl (UInt64.lt_iff_toNat_lt.mp (r1 e h))))
      (fun e h => (dottedLess_iff _ _).mpr (Or.inl (UInt64.lt_iff_toNat_lt.mp (r3 e h))))
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r1 e h)) r2
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r3 e h)) hcloud fuel hf
  unfold awset_add
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hlow, hup, heq, Option.bind_some, Option.pure_def, delta_count]
  exact ⟨out, rfl, hlive, hchk, hmodel⟩

/-- **`awset_remove_delta` is the model's `remove`.** With room in `dead`
for the entries of `key`: `Ok`, and the state after denotes
`DotStore.remove`. -/
theorem awset_remove_delta_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (key : UInt64) (dead : Array Dotted)
    (he : entries.size < 2 ^ 32) (hd : dead.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi, lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → e.key < key) ∧
      (∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
        e.key = key) ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → key < e.key) ∧
      (¬ dead.size < hi.toNat - lo.toNat →
        ∃ out out_dead,
          awset_remove_delta entries count key dead fuel =
            some (.Ok ⟨count - (hi - lo), ⟨0, 0⟩, false, hi - lo⟩, out, out_dead) ∧
          liveOf out (count - (hi - lo)) vv cl =
            clearState (liveOf entries count vv cl) lo.toNat hi.toNat ∧
          DotsChecked (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) ∧
          dotsOf (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) =
            DotStore.remove (dotsOf (liveOf entries count vv cl)) key) := by
  obtain ⟨lo, hi, hlow, hup, h1, h2, r1, r2, r3⟩ := key_range entries count key hcount
    c.1.entries_sorted fuel hf
  refine ⟨lo, hi, h1, h2, r1, r2, r3, fun hroom => ?_⟩
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel⟩ :=
    dots_clear_refines entries count vv cl lo hi dead true (· = key) he hd h1 h2 hcount c
      (fun h => hroom h.2) (fun e h hk => UInt64.lt_irrefl key (hk ▸ r1 e h)) r2
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r3 e h)) fuel hf
  unfold awset_remove_delta
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hlow, hup, heq, Option.bind_some, Option.pure_def]
  exact ⟨out, out_dead, rfl, hlive, hchk, hmodel⟩

/-- **`awset_remove`**, the form without a delta: it always succeeds on a
state `dots_valid` accepts. -/
theorem awset_remove_refines (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (cl : List UInt64) (key : UInt64)
    (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv cl)) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ lo hi out, lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ count.toNat ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).take lo.toNat → e.key < key) ∧
      (∀ e, e ∈ ((entries.toList.take count.toNat).drop lo.toNat).take (hi.toNat - lo.toNat) →
        e.key = key) ∧
      (∀ e, e ∈ (entries.toList.take count.toNat).drop hi.toNat → key < e.key) ∧
      awset_remove entries count key fuel = some (.Ok (count - (hi - lo)), out) ∧
      liveOf out (count - (hi - lo)) vv cl = clearState (liveOf entries count vv cl) lo.toNat hi.toNat ∧
      DotsChecked (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) ∧
      dotsOf (clearState (liveOf entries count vv cl) lo.toNat hi.toNat) =
        DotStore.remove (dotsOf (liveOf entries count vv cl)) key := by
  obtain ⟨lo, hi, hlow, hup, h1, h2, r1, r2, r3⟩ := key_range entries count key hcount
    c.1.entries_sorted fuel hf
  obtain ⟨out, out_dead, heq, _, _, hlive, hchk, hmodel⟩ :=
    dots_clear_refines entries count vv cl lo hi (Array.replicate 1 default) false (· = key) he
      (by simp) h1 h2 hcount c (fun h => Bool.noConfusion h.1)
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r1 e h)) r2
      (fun e h hk => UInt64.lt_irrefl key (hk ▸ r3 e h)) fuel hf
  refine ⟨lo, hi, out, h1, h2, r1, r2, r3, ?_, hlive, hchk, hmodel⟩
  unfold awset_remove
  simp only [shape_ok entries count he hcount, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    hlow, hup, heq, Option.bind_some, Option.pure_def, delta_count]

/-! ### Aliases: the flags and the set-valued map -/

theorem ewflag_enable_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (fuel : Nat) :
    ewflag_enable entries count vv actor fuel = mvreg_write entries count vv actor 0 fuel := by
  unfold ewflag_enable
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases mvreg_write entries count vv actor 0 fuel <;> rfl

theorem dwflag_disable_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (fuel : Nat) :
    dwflag_disable entries count vv actor fuel = mvreg_write entries count vv actor 0 fuel := by
  unfold dwflag_disable
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases mvreg_write entries count vv actor 0 fuel <;> rfl

theorem ewflag_disable_eq (entries : Array Dotted) (count : UInt32) (fuel : Nat) :
    ewflag_disable entries count fuel = awset_remove entries count 0 fuel := by
  unfold ewflag_disable
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases awset_remove entries count 0 fuel <;> rfl

theorem dwflag_enable_eq (entries : Array Dotted) (count : UInt32) (fuel : Nat) :
    dwflag_enable entries count fuel = awset_remove entries count 0 fuel := by
  unfold dwflag_enable
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases awset_remove entries count 0 fuel <;> rfl

/-- The packed key of the set-valued map: the map key in the high 32 bits,
the element in the low 32. -/
def ormapKey (k e : UInt32) : UInt64 := (k.toUInt64 <<< (32 : UInt64)) ||| e.toUInt64

theorem ormap_set_add_delta_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k e : UInt32) (dead : Array Dotted) (fuel : Nat) :
    ormap_set_add_delta entries count vv actor k e dead fuel =
      awset_add_delta entries count vv actor (ormapKey k e) dead fuel := by
  unfold ormap_set_add_delta ormap_key ormapKey
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases awset_add_delta entries count vv actor (k.toUInt64 <<< 32 ||| e.toUInt64) dead fuel <;> rfl

theorem ormap_set_add_eq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor k e : UInt32) (fuel : Nat) :
    ormap_set_add entries count vv actor k e fuel =
      awset_add entries count vv actor (ormapKey k e) fuel := by
  unfold ormap_set_add ormap_key ormapKey
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases awset_add entries count vv actor (k.toUInt64 <<< 32 ||| e.toUInt64) fuel <;> rfl

theorem ormap_set_remove_delta_eq (entries : Array Dotted) (count : UInt32) (k e : UInt32)
    (dead : Array Dotted) (fuel : Nat) :
    ormap_set_remove_delta entries count k e dead fuel =
      awset_remove_delta entries count (ormapKey k e) dead fuel := by
  unfold ormap_set_remove_delta ormap_key ormapKey
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases awset_remove_delta entries count (k.toUInt64 <<< 32 ||| e.toUInt64) dead fuel <;> rfl

theorem ormap_set_remove_eq (entries : Array Dotted) (count : UInt32) (k e : UInt32) (fuel : Nat) :
    ormap_set_remove entries count k e fuel = awset_remove entries count (ormapKey k e) fuel := by
  unfold ormap_set_remove ormap_key ormapKey
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases awset_remove entries count (k.toUInt64 <<< 32 ||| e.toUInt64) fuel <;> rfl

end Oak.Stdlib.Crdt.DotsAssignRefinement
