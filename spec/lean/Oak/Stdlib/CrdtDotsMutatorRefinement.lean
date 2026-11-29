import Oak.Stdlib.CrdtMutatorRefinement

/-!
# Oak.Stdlib.CrdtDotsMutatorRefinement — the dot store's context mutator

Continues `CrdtMutatorRefinement.lean` over the same extraction, for every
input, by induction over the fuel of each extracted loop.

* **`ctx_add` adds a dot and compacts** (`ctx_add_spec`). For a valid
  context — the first `count` cloud words strictly increasing, sequence
  numbers within `DOT_SEQ_MAX`, compact (`CtxValid`) — a dot whose actor is
  in the vector, room for one more cloud word, span lengths below `2 ^ 32`
  and fuel above `count + 2`, the vector and the live cloud `ctx_add`
  leaves are `compactL` of the old vector against `gsetUnion` of the old
  cloud and the dot: the same function `dots_merge` applies to a united
  cloud. So the context holds exactly the old dots and the new one
  (`ctx_add_has`) and is valid again (`ctx_add_valid`). The proof covers
  the three paths (covered by the vector; extends the vector, with the
  absorb loop and `words_shift_down` on both its paths; a new or present
  cloud dot, with the insertion of `gset_add`).
* **The deltas of the mutators** (`dots_assign_live_seq`,
  `dots_clear_no_live`, for every input and fuel): a successful
  `dots_assign` returns a delta with a live entry whose dot has a non-zero
  sequence number, and a successful `dots_clear` a delta without a live
  entry.
* **`dots_assign` does not compact** (`dots_assign_not_compact`, a
  kernel-checked instance): on the valid state with `vv = [0]` and the
  cloud dot `(0, 2)` it succeeds and leaves a state `dots_valid` refuses.

Not here: the refinement of `dots_assign` and `dots_clear` to the model
(`CrdtDotsAssignRefinement.lean`), and that of `dots_apply_delta`.
-/

namespace Oak.Stdlib.Crdt.DotsMutatorRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## Shifting words down -/

/-- The window loop of `words_shift_down` (gap one): positions from `i` to
the last but one receive their right neighbors. -/
theorem words_shift_down_loop1 (items : Array UInt64) (w_lo : Nat) (fuel : Nat) :
    ∀ (w : Array UInt64) (i : UInt32), w.size < 2 ^ 32 → 1 ≤ w.size → i.toNat ≤ w.size - 1 →
    w.size - i.toNat < fuel →
    ∃ w' i', words_shift_down.loop1 items w w_lo i fuel = some (items, w', i') ∧
      w'.size = w.size ∧
      ∀ p, w'.getD p 0 = if i.toNat ≤ p ∧ p < w.size - 1 then w.getD (p + 1) 0 else w.getD p 0 := by
  induction fuel with
  | zero => intro w i _ _ _ hf; omega
  | succ fuel ih =>
    intro w i hw h1 hi hf
    unfold words_shift_down.loop1
    have hm : (w.size.toUInt32 - 1).toNat = w.size - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, size_toUInt32 w hw]; show 1 ≤ w.size; omega), size_toUInt32 w hw]
      rfl
    by_cases hlt : i.toNat < w.size - 1
    · have hc : decide (i < w.size.toUInt32 - 1) = true := by
        apply decide_eq_true; rw [UInt32.lt_iff_toNat_lt, hm]; exact hlt
      simp only [hc, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨w', i', heq, hsz, hread⟩ := ih (w.setIfInBounds i.toNat (w.getD (i + 1).toNat 0)) (i + 1)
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

/-- The general loop of `words_shift_down`: positions `i - gap` up to
`count - gap` receive the words `gap` places to their right. -/
theorem words_shift_down_loop2 (count gap : UInt32) (fuel : Nat) :
    ∀ (items : Array UInt64) (i : UInt32), gap.toNat ≤ i.toNat → i.toNat ≤ count.toNat →
    count.toNat ≤ items.size → count.toNat - i.toNat < fuel →
    ∃ out i', words_shift_down.loop2 items count gap i fuel = some (out, i') ∧
      out.size = items.size ∧
      ∀ p, out.getD p 0 =
        if i.toNat - gap.toNat ≤ p ∧ p < count.toNat - gap.toNat then items.getD (p + gap.toNat) 0
        else items.getD p 0 := by
  induction fuel with
  | zero => intro items i _ _ _ hf; omega
  | succ fuel ih =>
    intro items i hg hi hc hf
    unfold words_shift_down.loop2
    by_cases hlt : i.toNat < count.toNat
    · have hcd : decide (i < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hcd, ↓reduceIte]
      have hclt := count.toNat_lt
      have hi1 := toNat_succ i (by omega)
      have hsub : (i - gap).toNat = i.toNat - gap.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hg)
      obtain ⟨out, i', heq, hsz, hread⟩ := ih (items.setIfInBounds (i - gap).toNat (items.getD i.toNat 0))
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
      refine ⟨items, i, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

/-- **`words_shift_down` closes a gap**: the words from `from` to `count`
move `gap` places down; the words below `from - gap` stay. -/
theorem words_shift_down_spec (items : Array UInt64) (from_ count gap : UInt32)
    (hs : items.size < 2 ^ 32) (hg : gap.toNat ≤ from_.toNat) (hfc : from_.toNat ≤ count.toNat)
    (hcs : count.toNat ≤ items.size) (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ out, words_shift_down items from_ count gap fuel = some ((), out) ∧ out.size = items.size ∧
      (∀ p, p < from_.toNat - gap.toNat → out.getD p 0 = items.getD p 0) ∧
      (∀ p, from_.toNat - gap.toNat ≤ p → p < count.toNat - gap.toNat →
        out.getD p 0 = items.getD (p + gap.toNat) 0) := by
  unfold words_shift_down
  by_cases hguard : gap.toNat ≠ 0 ∧ from_.toNat < count.toNat
  · obtain ⟨hg0, hlt⟩ := hguard
    have hc1 : (gap != 0) = true := by
      rw [bne_iff_ne]; intro h; rw [h] at hg0; exact hg0 rfl
    have hc2 : decide (gap ≤ from_) = true := decide_eq_true (UInt32.le_iff_toNat_le.mpr hg)
    have hc3 : decide (from_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
    have hc4 : decide (count ≤ items.size.toUInt32) = true := by
      apply decide_eq_true; rw [UInt32.le_iff_toNat_le, size_toUInt32 items hs]; exact hcs
    simp only [hc1, hc2, hc3, hc4, Bool.and_self, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
    by_cases hg1 : gap = 1
    · subst hg1
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [h1] at hg hg0 ⊢
      have hfrom := toNat_pred from_ hg
      have hwsz : (items.extract (from_ - 1).toNat count.toNat).size = count.toNat - (from_.toNat - 1) := by
        rw [hfrom]; simp; omega
      have hw32 := size_toUInt32 (items.extract (from_ - 1).toNat count.toNat) (by rw [hwsz]; omega)
      have hc5 : decide ((items.extract (from_ - 1).toNat count.toNat).size.toUInt32 ≥ 1) = true := by
        apply decide_eq_true
        show (1 : UInt32) ≤ _
        rw [UInt32.le_iff_toNat_le, hw32, hwsz, h1]; omega
      obtain ⟨w', i', heq, hsz, hread⟩ := words_shift_down_loop1 items (from_ - 1).toNat fuel
        (items.extract (from_ - 1).toNat count.toNat) 0 (by rw [hwsz]; omega) (by rw [hwsz]; omega)
        (by simp) (by rw [hwsz]; simp; omega)
      simp only [beq_self_eq_true, ↓reduceIte, hc5, heq, Option.bind_some]
      have hw' : (from_ - 1).toNat + w'.size ≤ items.size := by rw [hsz, hwsz, hfrom]; omega
      have hrd : ∀ p, (((items.extract 0 (from_ - 1).toNat ++ w') ++
            items.extract ((from_ - 1).toNat + w'.size) items.size).extract 0 (from_ - 1).toNat ++ w' ++
          (((items.extract 0 (from_ - 1).toNat ++ w') ++
            items.extract ((from_ - 1).toNat + w'.size) items.size).extract
              ((from_ - 1).toNat + w'.size)
              ((items.extract 0 (from_ - 1).toNat ++ w') ++
                items.extract ((from_ - 1).toNat + w'.size) items.size).size)).getD p 0 =
          if (from_ - 1).toNat ≤ p ∧ p < (from_ - 1).toNat + w'.size then w'.getD (p - (from_ - 1).toNat) 0
          else items.getD p 0 := by
        intro p
        rw [getD_window _ _ _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), getD_window _ _ _ _ _ hw']
        by_cases hp : (from_ - 1).toNat ≤ p ∧ p < (from_ - 1).toNat + w'.size
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp]
      refine ⟨_, rfl, ?_, fun p hp => ?_, fun p hp1 hp2 => ?_⟩
      · rw [window_size _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), window_size _ _ _ hw']
      · rw [hrd, if_neg (by rw [hfrom]; omega)]
      · rw [hrd, hsz, hwsz, hfrom, if_pos (by omega), hread, hwsz, if_pos (by simp; omega),
          getD_extract _ _ _ _ _ hcs (by rw [hfrom]; omega), hfrom]
        congr 1; omega
    · have hc5 : (gap == 1) = false := beq_false_of_ne hg1
      obtain ⟨out, i', heq, hsz, hread⟩ := words_shift_down_loop2 count gap fuel items from_ hg hfc hcs
        (by omega)
      simp only [hc5, Bool.false_eq_true, ↓reduceIte, heq, Option.bind_some]
      refine ⟨out, rfl, hsz, fun p hp => ?_, fun p hp1 hp2 => ?_⟩
      · rw [hread, if_neg (by omega)]
      · rw [hread, if_pos ⟨hp1, hp2⟩]
  · have hcond : ((((gap != 0) && decide (gap ≤ from_)) && decide (from_ < count)) &&
        decide (count ≤ items.size.toUInt32)) = false := by
      by_cases hg0 : gap.toNat = 0
      · have : gap = 0 := UInt32.toNat.inj hg0
        simp [this]
      · have hnl : decide (from_ < count) = false :=
          decide_eq_false (fun h => hguard ⟨hg0, UInt32.lt_iff_toNat_lt.mp h⟩)
        simp [hnl]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    refine ⟨items, rfl, rfl, fun p _ => rfl, fun p hp1 hp2 => ?_⟩
    by_cases hg0 : gap.toNat = 0
    · rw [hg0]; rfl
    · exfalso; exact hguard ⟨hg0, by omega⟩

/-! ## Contexts: helpers -/

/-- A valid context, the context part of `DotsValid`: the cloud strictly
increasing, sequence numbers within `DOT_SEQ_MAX`, and compact. -/
structure CtxValid (vv : Array UInt64) (cl : List UInt64) : Prop where
  cloud_sorted : cl.Pairwise (· < ·)
  seqs : ∀ k, k < vv.size → vv.getD k 0 ≤ DOT_SEQ_MAX
  compact : ∀ d, d ∈ cl → (dotActor d).toNat < vv.size ∧
    (vv.getD (dotActor d).toNat 0).toNat + 1 < (dotSeq d).toNat

/-- Packed dots are ordered by actor first. -/
theorem actor_mono (w w' : UInt64) (h : w ≤ w') : dotActor w ≤ dotActor w' := by
  unfold dotActor at *
  bv_decide (config := { timeout := 120 })

/-- A cloud dot the compaction keeps under the vector `vv`. -/
def Kept (vv : Array UInt64) (d : UInt64) : Prop :=
  (dotActor d).toNat < vv.size →
    ¬ dotSeq d ≤ vv.getD (dotActor d).toNat 0 ∧ ¬ dotSeq d - vv.getD (dotActor d).toNat 0 = 1

theorem kept_of_gap (vv : Array UInt64) (d : UInt64)
    (h : (vv.getD (dotActor d).toNat 0).toNat + 1 < (dotSeq d).toNat) : Kept vv d := by
  intro _
  have h2 : ¬ dotSeq d ≤ vv.getD (dotActor d).toNat 0 := by rw [UInt64.le_iff_toNat_le]; omega
  exact ⟨h2, by rw [extends_iff _ _ h2]; omega⟩

/-- Compaction passes over kept dots. -/
theorem compactL_append_kept : ∀ (A : List UInt64) (vv : Array UInt64) (B : List UInt64),
    (∀ d, d ∈ A → Kept vv d) →
    compactL vv (A ++ B) = ((compactL vv B).1, A ++ (compactL vv B).2) := by
  intro A
  induction A with
  | nil => intro vv B _; rfl
  | cons d A ih =>
    intro vv B h
    have ih' := ih vv B (fun d' hd' => h d' (List.mem_cons_of_mem d hd'))
    rw [List.cons_append, compactL]
    by_cases h1 : (dotActor d).toNat < vv.size
    · obtain ⟨h2, h3⟩ := h d List.mem_cons_self h1
      rw [if_pos h1, if_neg h2, if_neg h3, ih']
      rfl
    · rw [if_neg h1, ih']
      rfl

theorem compactL_all_kept (A : List UInt64) (vv : Array UInt64) (h : ∀ d, d ∈ A → Kept vv d) :
    compactL vv A = (vv, A) := by
  have := compactL_append_kept A vv [] h
  simpa [compactL] using this

/-- Inserting a word between the words below it and the words above it is
the union with the singleton. -/
theorem gsetUnion_insert (k : UInt64) : ∀ (A B : List UInt64), (∀ x, x ∈ A → x < k) →
    (∀ x, x ∈ B → k < x) → gsetUnion (A ++ B) [k] = A ++ k :: B := by
  intro A
  induction A with
  | nil =>
    intro B _ hB
    cases B with
    | nil => simp [gsetUnion]
    | cons b B' =>
      have hkb := hB b List.mem_cons_self
      have hnb : ¬ b < k := fun h => UInt64.lt_irrefl _ (UInt64.lt_trans h hkb)
      rw [List.nil_append, gsetUnion, if_neg hnb, if_pos hkb, gsetUnion_nil_right]
      rfl
  | cons a A ih =>
    intro B hA hB
    rw [List.cons_append, gsetUnion, if_pos (hA a List.mem_cons_self),
      ih B (fun x hx => hA x (List.mem_cons_of_mem a hx)) hB]
    rfl

theorem take_split {α : Type} (l : List α) (a n : Nat) (h : a ≤ n) :
    l.take n = l.take a ++ (l.drop a).take (n - a) := by
  rw [← List.take_append_drop a (l.take n), List.take_take, List.drop_take, Nat.min_eq_left h]

/-- Membership in the slice `[lo, hi)`, by index. -/
theorem mem_slice_iff {α : Type} (xs : Array α) (d : α) (lo hi : Nat) (hhi : hi ≤ xs.size) (e : α) :
    e ∈ (xs.toList.drop lo).take (hi - lo) ↔ ∃ p, lo ≤ p ∧ p < hi ∧ xs.getD p d = e := by
  constructor
  · intro h
    obtain ⟨i, hi', hie⟩ := List.getElem_of_mem h
    have hi2 : i < hi - lo := by simp at hi'; omega
    refine ⟨lo + i, by omega, by omega, ?_⟩
    rw [getD_getElem xs _ d (by omega)]
    simpa using hie
  · rintro ⟨p, hp1, hp2, rfl⟩
    rw [getD_getElem xs p d (by omega)]
    apply List.mem_iff_getElem.mpr
    refine ⟨p - lo, by simp; omega, ?_⟩
    simp
    congr 1; omega

/-- The live prefix after a gap `[a, e)` is closed. -/
theorem take_eq_splice (cloud out : Array UInt64) (a e n : Nat) (hae : a ≤ e) (hen : e ≤ n)
    (hn : n ≤ cloud.size) (hsz : out.size = cloud.size)
    (h1 : ∀ p, p < a → out.getD p 0 = cloud.getD p 0)
    (h2 : ∀ p, a ≤ p → p < n - (e - a) → out.getD p 0 = cloud.getD (p + (e - a)) 0) :
    out.toList.take (n - (e - a)) = cloud.toList.take a ++ (cloud.toList.drop e).take (n - e) := by
  apply List.ext_getElem
  · simp; omega
  · intro p hp1 hp2
    have hp : p < n - (e - a) := by simp at hp1; omega
    rw [List.getElem_take, List.getElem_append]
    by_cases hpa : p < a
    · have := h1 p hpa
      rw [getD_getElem out p 0 (by omega), getD_getElem cloud p 0 (by omega)] at this
      have hlen : p < (cloud.toList.take a).length := by simp; omega
      rw [dif_pos hlen, List.getElem_take]
      simpa using this
    · have := h2 p (by omega) hp
      rw [getD_getElem out p 0 (by omega), getD_getElem cloud _ 0 (by omega)] at this
      have hlen : ¬ p < (cloud.toList.take a).length := by simp; omega
      simp only [Array.getElem_toList] at this ⊢
      rw [dif_neg hlen, this]
      simp
      congr 1; omega

/-! ## Contexts: the absorb loop of `ctx_add` -/

theorem ctx_absorb_done (vv cloud : Array UInt64) (count actor end_ : UInt32) (fuel : Nat) :
    ctx_add.loop1 vv cloud count actor end_ false (fuel + 1) = some (vv, end_, false) := by
  unfold ctx_add.loop1
  simp

/-- The absorb loop: it consumes cloud dots from `end` on while each is the
actor's next dot or already covered; the compaction of what it consumed
has the same effect on the vector. -/
theorem ctx_absorb_loop (cloud : Array UInt64) (count actor : UInt32)
    (hcs : count.toNat ≤ cloud.size) (fuel : Nat) : ∀ (vv : Array UInt64) (end_ : UInt32),
    vv.size < 2 ^ 32 → actor.toNat < vv.size → vv.getD actor.toNat 0 ≤ DOT_SEQ_MAX →
    end_.toNat ≤ count.toNat → count.toNat - end_.toNat + 1 < fuel →
    ∃ vv' end' more', ctx_add.loop1 vv cloud count actor end_ true fuel = some (vv', end', more') ∧
      end_.toNat ≤ end'.toNat ∧ end'.toNat ≤ count.toNat ∧ vv'.size = vv.size ∧
      (∀ k, k ≠ actor.toNat → vv'.getD k 0 = vv.getD k 0) ∧
      vv'.getD actor.toNat 0 ≤ DOT_SEQ_MAX ∧
      compactL vv ((cloud.toList.drop end_.toNat).take (count.toNat - end_.toNat)) =
        compactL vv' ((cloud.toList.drop end'.toNat).take (count.toNat - end'.toNat)) ∧
      (end'.toNat < count.toNat →
        ¬ (dotActor (cloud.getD end'.toNat 0) = actor ∧
          dotSeq (cloud.getD end'.toNat 0) ≤ vv'.getD actor.toNat 0 + 1)) := by
  induction fuel with
  | zero => intro vv end_ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro vv end_ hv hact hmax hend hf
    unfold ctx_add.loop1
    by_cases hlt : end_.toNat < count.toNat
    · have hcd : decide (end_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hcd, Bool.and_self, ↓reduceIte, dot_actor_eq, dot_seq_eq, Option.bind_eq_bind,
        Option.bind_some, max_merge_eq, Option.pure_def]
      by_cases hcond : dotActor (cloud.getD end_.toNat 0) = actor ∧
          dotSeq (cloud.getD end_.toNat 0) ≤ vv.getD actor.toNat 0 + 1
      · have hb : ((dotActor (cloud.getD end_.toNat 0) == actor) &&
            decide (dotSeq (cloud.getD end_.toNat 0) ≤ vv.getD actor.toNat 0 + 1)) = true := by
          rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hcond
        simp only [hb, ↓reduceIte, Option.bind_some]
        have he1 := toNat_succ end_ (by have := count.toNat_lt; omega)
        have hmaxn := hmax
        rw [UInt64.le_iff_toNat_le, seq_max_toNat] at hmaxn
        have hv1 := toNat_succ64 (vv.getD actor.toNat 0) (by omega)
        have hR : (cloud.toList.drop end_.toNat).take (count.toNat - end_.toNat) =
            cloud.getD end_.toNat 0 ::
              (cloud.toList.drop (end_.toNat + 1)).take (count.toNat - (end_.toNat + 1)) := by
          rw [drop_cons_getD cloud end_.toNat 0 (by omega),
            show count.toNat - end_.toNat = (count.toNat - (end_.toNat + 1)) + 1 by omega,
            List.take_succ_cons]
        obtain ⟨vv', end', more', heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih
          (vv.setIfInBounds actor.toNat (maxJoin (vv.getD actor.toNat 0) (dotSeq (cloud.getD end_.toNat 0))))
          (end_ + 1) (by rw [Array.size_setIfInBounds]; exact hv)
          (by rw [Array.size_setIfInBounds]; exact hact)
          (by rw [getD_setIfInBounds, if_pos ⟨rfl, hact⟩]; exact maxJoin_le _ _ _ hmax (dotSeq_le _))
          (by omega) (by omega)
        rw [he1] at h1 h6
        rw [Array.size_setIfInBounds] at h3
        refine ⟨vv', end', more', heq, by omega, h2, h3, ?_, h5, ?_, h7⟩
        · intro k hk
          rw [h4 k hk, getD_setIfInBounds, if_neg (fun h => hk h.1.symm)]
        · rw [← h6, hR, compactL, if_pos (by rw [hcond.1]; exact hact), hcond.1]
          by_cases hle : dotSeq (cloud.getD end_.toNat 0) ≤ vv.getD actor.toNat 0
          · rw [if_pos hle]
            have hmj : maxJoin (vv.getD actor.toNat 0) (dotSeq (cloud.getD end_.toNat 0)) =
                vv.getD actor.toNat 0 := by
              apply UInt64.toNat.inj
              rw [maxJoin_toNat]; rw [UInt64.le_iff_toNat_le] at hle; omega
            have hsame : vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0) = vv := by
              apply ext_getD (Array.size_setIfInBounds ..)
              intro k _
              rw [getD_setIfInBounds]
              by_cases h : actor.toNat = k ∧ actor.toNat < vv.size
              · rw [if_pos h, h.1]
              · rw [if_neg h]
            rw [hmj, hsame]
          · have hext : dotSeq (cloud.getD end_.toNat 0) - vv.getD actor.toNat 0 = 1 := by
              rw [extends_iff _ _ hle]
              have h2' := hcond.2
              rw [UInt64.le_iff_toNat_le, hv1] at h2'
              rw [UInt64.le_iff_toNat_le] at hle
              omega
            have hmj : maxJoin (vv.getD actor.toNat 0) (dotSeq (cloud.getD end_.toNat 0)) =
                dotSeq (cloud.getD end_.toNat 0) := by
              apply UInt64.toNat.inj
              rw [maxJoin_toNat]; rw [UInt64.le_iff_toNat_le] at hle; omega
            rw [if_neg hle, if_pos hext, hmj]
      · have hb : ((dotActor (cloud.getD end_.toNat 0) == actor) &&
            decide (dotSeq (cloud.getD end_.toNat 0) ≤ vv.getD actor.toNat 0 + 1)) = false := by
          rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          by_cases h : dotActor (cloud.getD end_.toNat 0) = actor
          · exact Or.inr (fun h' => hcond ⟨h, h'⟩)
          · exact Or.inl h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        rw [ctx_absorb_done]
        exact ⟨vv, end_, false, rfl, Nat.le_refl _, hend, rfl, fun _ _ => rfl, hmax, rfl,
          fun _ => hcond⟩
    · have hcd : decide (end_ < count) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨vv, end_, true, rfl, Nat.le_refl _, hend, rfl, fun _ _ => rfl, hmax, rfl,
        fun h => absurd h hlt⟩

/-! ## Contexts: `ctx_add` -/

/-- Where the binary search stopped decides membership. -/
theorem lower_found (cloud : Array UInt64) (count at_ : UInt32) (dot : UInt64)
    (hcount : count.toNat ≤ cloud.size)
    (hsorted : ∀ p q, p < q → q < count.toNat → cloud.getD p 0 < cloud.getD q 0)
    (hbelow : ∀ p, p < at_.toNat → cloud.getD p 0 < dot)
    (habove : ∀ p, at_.toNat ≤ p → p < count.toNat → dot ≤ cloud.getD p 0) :
    dot ∈ cloud.toList.take count.toNat ↔ at_.toNat < count.toNat ∧ cloud.getD at_.toNat 0 = dot := by
  rw [mem_take_iff cloud 0 count.toNat hcount]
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

/-- The insertion `gset_add` performs, as the two steps `ctx_add` repeats. -/
theorem gset_insert_take (items o1 : Array UInt64) (count at_ : UInt32) (key : UInt64)
    (hs : items.size < 2 ^ 32) (hroom : count.toNat < items.size)
    (hv : GSetValid (items.toList.take count.toNat)) (fuel : Nat) (hf : count.toNat < fuel)
    (hlow : gset_lower_span items count key fuel = some (at_, items))
    (hshift : words_shift_up items at_ count fuel = some ((), o1))
    (hnot : ¬ key ∈ items.toList.take count.toNat)
    (hcond : (decide (at_ < count) && (items.getD at_.toNat 0 == key)) = false) :
    (o1.setIfInBounds at_.toNat key).size = items.size ∧
    (o1.setIfInBounds at_.toNat key).toList.take (count.toNat + 1) =
      gsetUnion (items.toList.take count.toNat) [key] := by
  obtain ⟨out, heq, hsz, _, htake, _⟩ :=
    (gset_add_spec items count key hs (by omega) hv fuel hf).2.2 hnot hroom
  have hc0 : decide (count > items.size.toUInt32) = false := by
    apply decide_eq_false
    show ¬ items.size.toUInt32 < count
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hs]; omega
  have hc2 : (count == items.size.toUInt32) = false := by
    apply beq_false_of_ne
    intro h
    have := congrArg UInt32.toNat h
    rw [size_toUInt32 items hs] at this; omega
  unfold gset_add at heq
  simp only [hc0, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, hlow, Option.bind_some, hcond,
    hc2, hshift, Option.pure_def, Option.some.injEq, Prod.mk.injEq, true_and] at heq
  rw [heq]
  exact ⟨hsz, htake⟩

/-- **`ctx_add` adds a dot and compacts.** For a valid context (cloud
strictly increasing in its first `count` words, sequence numbers within
`DOT_SEQ_MAX`, compact), a dot whose actor is in the vector, and room for
one more cloud word: the vector and the live cloud it leaves are the
compaction `compactL` of the old vector against the old cloud united with
the dot. -/
theorem ctx_add_spec (vv cloud : Array UInt64) (count : UInt32) (dot : UInt64)
    (hv : vv.size < 2 ^ 32) (hc : cloud.size < 2 ^ 32) (hroom : count.toNat < cloud.size)
    (val : CtxValid vv (cloud.toList.take count.toNat)) (hact : (dotActor dot).toNat < vv.size)
    (fuel : Nat) (hf : count.toNat + 2 < fuel) :
    ∃ count' cloud', ctx_add vv cloud count dot fuel =
        some (count', (compactL vv (gsetUnion (cloud.toList.take count.toNat) [dot])).1, cloud') ∧
      cloud'.size = cloud.size ∧ count'.toNat ≤ count.toNat + 1 ∧
      cloud'.toList.take count'.toNat =
        (compactL vv (gsetUnion (cloud.toList.take count.toNat) [dot])).2 := by
  have hcount : count.toNat ≤ cloud.size := by omega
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
    exact ⟨count, cloud, rfl, rfl, by omega, rfl⟩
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
      refine ⟨_, out, rfl, hosz, by rw [hcnt]; omega, ?_⟩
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
        exact ⟨count, cloud, rfl, rfl, by omega, rfl⟩
      · -- A new cloud dot.
        have hnot : ¬ dot ∈ cloud.toList.take count.toNat := fun h => hpres (hfound.mp h)
        have hb2 : (decide (at_ < count) && (cloud.getD at_.toNat 0 == dot)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
            UInt32.lt_iff_toNat_lt]
          by_cases h : at_.toNat < count.toNat
          · exact Or.inr (fun h' => hpres ⟨h, h'⟩)
          · exact Or.inl h
        obtain ⟨o1, hshift, _, _⟩ := words_shift_up_spec cloud at_ count hc hat hroom fuel (by omega)
        obtain ⟨hsz, htake⟩ := gset_insert_take cloud o1 count at_ dot hc hroom val.cloud_sorted fuel
          (by omega) hlow hshift hnot hb2
        have hall : ∀ d, d ∈ gsetUnion (cloud.toList.take count.toNat) [dot] → Kept vv d := by
          intro d hd
          rcases (gsetUnion_mem _ _ d).mp hd with h | h
          · exact hkept d h
          · rw [List.mem_singleton.mp h]; exact hkdot
        have hc1 := toNat_succ count (by omega)
        simp only [hb2, Bool.false_eq_true, ↓reduceIte, hshift, Option.bind_some,
          compactL_all_kept _ _ hall]
        exact ⟨_, _, rfl, hsz, by rw [hc1]; omega, by rw [hc1]; exact htake⟩

/-- **The context after `ctx_add` holds the old dots and the new one.** -/
theorem ctx_add_has (vv : Array UInt64) (pre : List UInt64) (dot w : UInt64) :
    ctxHas (compactL vv (gsetUnion pre [dot])).1 (compactL vv (gsetUnion pre [dot])).2 w ↔
      ctxHas vv pre w ∨ w = dot := by
  rw [compactL_ctxHas]
  unfold ctxHas
  rw [gsetUnion_mem, List.mem_singleton]
  grind

/-- **`ctx_add` keeps the context valid.** -/
theorem ctx_add_valid (vv : Array UInt64) (pre : List UInt64) (dot : UInt64) (val : CtxValid vv pre)
    (hact : (dotActor dot).toNat < vv.size) :
    CtxValid (compactL vv (gsetUnion pre [dot])).1 (compactL vv (gsetUnion pre [dot])).2 where
  cloud_sorted := List.Pairwise.sublist (compactL_sublist _ _)
    (gsetUnion_valid _ _ val.cloud_sorted (List.pairwise_singleton _ _))
  seqs := by
    intro k hk
    rw [compactL_size] at hk
    exact compactL_seqs _ _ val.seqs k hk
  compact := by
    intro d hd
    have := compactL_compact (gsetUnion pre [dot]) vv
      (gsetUnion_valid _ _ val.cloud_sorted (List.pairwise_singleton _ _)) (by
        intro d' hd'
        rcases (gsetUnion_mem _ _ d').mp hd' with h | h
        · exact (val.compact d' h).1
        · rw [List.mem_singleton.mp h]; exact hact) d hd
    rw [compactL_size]
    exact this

/-! ## The deltas the mutators produce -/

theorem pack_seq_ne_zero (actor : UInt32) (v : UInt64) (ha : actor < DOT_ACTOR_LIMIT)
    (hv : v < DOT_SEQ_MAX) :
    dotSeq ((actor.toUInt64 <<< (48 : UInt64)) ||| ((v + 1) &&& DOT_SEQ_MAX)) ≠ 0 := by
  unfold dotSeq DOT_SEQ_MAX DOT_ACTOR_LIMIT at *
  bv_decide (config := { timeout := 120 })

/-- **`dots_assign` never produces a sequence-0 dot.** Whenever it
succeeds, the delta carries a live entry and that entry's dot has a
non-zero sequence number: for every input and fuel. -/
theorem dots_assign_live_seq (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (actor : UInt32) (key : UInt64) (lo hi : UInt32) (dead : Array Dotted) (record : Bool)
    (fuel : Nat) (d : Delta) (out : Array Dotted) (out_vv : Array UInt64) (out_dead : Array Dotted)
    (h : dots_assign entries count vv actor key lo hi dead record fuel =
      some (.Ok d, out, out_vv, out_dead)) :
    d.has_live = true ∧ dotSeq d.live.dot ≠ 0 := by
  unfold dots_assign at h
  simp only [Option.bind_eq_bind, dot_pack, Option.pure_def, Option.bind_some] at h
  split at h
  · simp at h
  · rename_i hguard
    split at h
    · simp at h
    · rename_i hover
      split at h
      · simp at h
      · rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h2⟩
        have hactor : actor < DOT_ACTOR_LIMIT := by
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hguard
          exact UInt32.not_le.mp (fun hge => hguard (Or.inr hge))
        have hv : vv.getD actor.toNat 0 < DOT_SEQ_MAX := by
          rw [decide_eq_true_eq] at hover
          exact UInt64.not_le.mp hover
        have hne := pack_seq_ne_zero actor _ hactor hv
        rcases Option.bind_eq_some_iff.mp hp with ⟨p1, hp1, e1⟩
        rcases Option.bind_eq_some_iff.mp hp1 with ⟨p2, hp2, e2⟩
        rcases Option.bind_eq_some_iff.mp hp2 with ⟨x, _, hx⟩
        rcases Option.bind_eq_some_iff.mp hx with ⟨en, _, hen⟩
        simp only [Option.some.injEq] at h2 e1 e2 hen
        subst hen; subst e2; subst e1
        simp only [Prod.mk.injEq, Result_Delta_Error.Ok.injEq] at h2
        rw [← h2.1]
        exact ⟨rfl, hne⟩

/-- **`dots_clear` produces a delta without a live entry**, whenever it
succeeds. -/
theorem dots_clear_no_live (entries : Array Dotted) (count lo hi : UInt32) (dead : Array Dotted)
    (record : Bool) (fuel : Nat) (d : Delta) (out out_dead : Array Dotted)
    (h : dots_clear entries count lo hi dead record fuel = some (.Ok d, out, out_dead)) :
    d.has_live = false := by
  unfold dots_clear at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · simp at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, h2⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨x, _, hx⟩
    rcases Option.bind_eq_some_iff.mp hx with ⟨y, _, hy⟩
    simp only [Option.some.injEq] at h2 hy
    subst hy
    simp only [Prod.mk.injEq, Result_Delta_Error.Ok.injEq] at h2
    rw [← h2.1]

/-- **`dots_assign` does not compact the context.** It advances the
actor's vector entry without looking at the cloud, so a state whose cloud
holds the dot after the next one of that actor is valid before the call and
not after it. The witness: one actor with `vv = [0]`, the cloud holding the
dot `(0, 2)`, no entries; `dots_assign` for actor 0 succeeds, sets
`vv = [1]`, and `dots_valid` then refuses the state (the cloud dot `(0, 2)`
is adjacent to the vector). A replica that only assigns under its own actor
never holds a cloud dot of that actor, so it does not reach this state. -/
theorem dots_assign_not_compact :
    dots_valid #[] #[0] #[2] 8 = some true ∧
    dots_assign #[default] 0 #[0] 0 7 0 0 #[] false 8 =
      some (.Ok { count := 1, live := { key := 7, dot := 1 }, has_live := true, dead := 0 },
        #[{ key := 7, dot := 1 }], #[1], #[]) ∧
    dots_valid #[{ key := 7, dot := 1 }] #[1] #[2] 8 = some false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Oak.Stdlib.Crdt.DotsMutatorRefinement
