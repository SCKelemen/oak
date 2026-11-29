import Oak.Stdlib.CrdtDotsMutatorRefinement

/-!
# Oak.Stdlib.CrdtDotsAssignRefinement — the dot store's entry mutators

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

Not here: `dots_apply_delta`, the delta-mutator law and the public
wrappers.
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

end Oak.Stdlib.Crdt.DotsAssignRefinement
