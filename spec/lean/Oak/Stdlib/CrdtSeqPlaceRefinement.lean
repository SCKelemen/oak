import Oak.Stdlib.CrdtSeqRefinement

/-!
# Oak.Stdlib.CrdtSeqPlaceRefinement — `seq_place` of `stdlib/crdt_seq.oak`

The code-level statement of the extracted `seq_place` (`CrdtExtracted.lean`):
what it writes to the node storage and to the index, word by word, for a
node that the live prefix does not hold and an order slot `k` at or below
the node count. Nothing here is about the document order; the insert
theorems are built on `seq_place_spec`.

* The nodes: the new node goes to the array position `a` of its id; the
  nodes below `a` stay and the live nodes from `a` on move up by one.
* The order column: every slot word is renumbered (`bump a`: array
  positions at or above `a` grow by one, the deleted bit stays), the slots
  from `k` on move to the next slot, and slot `k` names `a` with the
  deleted bit of the node.
* The two depth columns (`rWord`, `lWord`): the slots from `k` on move to
  the next slot and slot `k` gets the given depths.
* The header: word 0 is the count plus one; word 1 grows by one when the
  node is visible.
* The block counts: the count of each block of 256 slots is again the
  number of its visible slots (`liveUpTo` of the new index).

Also here: the columns' addresses as naturals (`seqr_toNat`, `seql_toNat`),
`seq_lower_span` (`seq_lower_span_spec`), `seq_nodes_shift_up`
(`seq_nodes_shift_up_spec`) and `seq_words_close` (`seq_words_close_spec`).
-/

set_option autoImplicit false
-- `omega` over multiples of the block size 256 recurses past the default depth.
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-- The word of slot `q` in the right-child depth column (`index[seq_r(c, q)]`). -/
def rWord (index : Array UInt32) (q : Nat) : UInt32 := index.getD (2 + 2 * cap index - 1 - q) 0

/-- The same for the left-child depth column (`index[seq_l(c, q)]`). -/
def lWord (index : Array UInt32) (q : Nat) : UInt32 := index.getD (2 + 3 * cap index - 1 - q) 0

/-- Renumbering a slot word: array positions at or above `a` grow by one. -/
def bump (a : Nat) (w : UInt32) : UInt32 := if a ≤ slotAt w then w + 1 else w

theorem slot_ne_max (w : UInt32) (h : slotAt w < 2147483647) : w &&& SEQ_SLOT ≠ 2147483647 := by
  intro he
  unfold slotAt at h
  rw [he] at h
  exact absurd h (by decide)

theorem slotAt_bump (a : Nat) (w : UInt32) (h : slotAt w < 2147483647) :
    slotAt (bump a w) = if a ≤ slotAt w then slotAt w + 1 else slotAt w := by
  unfold bump
  by_cases ha : a ≤ slotAt w
  · rw [if_pos ha, if_pos ha]
    have hne := slot_ne_max w h
    have : (w + 1) &&& SEQ_SLOT = (w &&& SEQ_SLOT) + 1 := by
      unfold SEQ_SLOT at hne ⊢
      bv_decide (config := { timeout := 120 })
    unfold slotAt at h ⊢
    rw [this, toNat_succ _ (by omega)]
  · rw [if_neg ha, if_neg ha]

theorem slotGone_bump (a : Nat) (w : UInt32) (h : slotAt w < 2147483647) :
    slotGone (bump a w) = slotGone w := by
  unfold bump
  by_cases ha : a ≤ slotAt w
  · rw [if_pos ha]
    have hne := slot_ne_max w h
    have : (w + 1) &&& SEQ_GONE = w &&& SEQ_GONE := by
      unfold SEQ_SLOT at hne
      unfold SEQ_GONE
      bv_decide (config := { timeout := 120 })
    unfold slotGone
    rw [this]
  · rw [if_neg ha]

/-! ## Addresses of the depth columns -/

theorem seqr_toNat (c q : UInt32) (hc : 2 + 2 * c.toNat < 2 ^ 32) (hq : q.toNat < c.toNat) :
    (SEQ_HEAD + c + c - 1 - q).toNat = 2 + 2 * c.toNat - 1 - q.toNat := by
  have h1 : (SEQ_HEAD + c).toNat = 2 + c.toNat := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show 2 + c.toNat < 2 ^ 32; omega)
  have h2 : (SEQ_HEAD + c + c).toNat = 2 + 2 * c.toNat := by
    rw [UInt32.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)
  have h3 : (SEQ_HEAD + c + c - 1).toNat = 2 + 2 * c.toNat - 1 := by
    rw [toNat_pred _ (by omega), h2]
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h3]; omega), h3]

theorem seql_toNat (c q : UInt32) (hc : 2 + 3 * c.toNat < 2 ^ 32) (hq : q.toNat < c.toNat) :
    (SEQ_HEAD + c + c + c - 1 - q).toNat = 2 + 3 * c.toNat - 1 - q.toNat := by
  have h1 : (SEQ_HEAD + c).toNat = 2 + c.toNat := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show 2 + c.toNat < 2 ^ 32; omega)
  have h2 : (SEQ_HEAD + c + c).toNat = 2 + 2 * c.toNat := by
    rw [UInt32.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)
  have h2' : (SEQ_HEAD + c + c + c).toNat = 2 + 3 * c.toNat := by
    rw [UInt32.toNat_add, h2]; exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)
  have h3 : (SEQ_HEAD + c + c + c - 1).toNat = 2 + 3 * c.toNat - 1 := by
    rw [toNat_pred _ (by omega), h2']
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h3]; omega), h3]

/-! ## `seq_lower_span` -/

/-- **`seq_lower_span` returns the first live position whose id is not
below `id`**, on a sorted live prefix. -/
theorem seq_lower_span_spec (nodes : Array SeqNode) (count : UInt32) (hsz : nodes.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hs : IdSorted (live nodes count)) (id : UInt64) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ lo', seq_lower_span nodes count id fuel = some (lo', nodes) ∧
      lo'.toNat ≤ count.toNat ∧ (∀ p, p < lo'.toNat → idAt nodes p < id) ∧
      (∀ p, lo'.toNat ≤ p → p < count.toNat → ¬ idAt nodes p < id) := by
  have hlt : ∀ p q, p < q → q < count.toNat → idAt nodes p < idAt nodes q := by
    intro p q hpq hq
    have := hs.lt p q hpq (by rw [live_size _ _ hc]; exact hq)
    unfold idAt at this
    rwa [getD_live _ _ hc p (by omega), getD_live _ _ hc q hq] at this
  unfold seq_lower_span
  by_cases hfast : count.toNat = 0 ∨ idAt nodes (count.toNat - 1) < id
  · refine ⟨count, ?_, Nat.le_refl _, ?_, fun p hp hps => absurd hps (by omega)⟩
    · have hb : ((count == 0) || decide ((nodes.getD (count - 1).toNat default).id_ < id)) = true := by
        rw [first_or, decide_eq_true_eq]
        intro h1
        rw [toNat_pred count h1]
        exact hfast.resolve_left (by omega)
      simp only [hb, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    · intro p hp
      rcases hfast with h0 | hlast
      · omega
      · by_cases hpl : p = count.toNat - 1
        · rw [hpl]; exact hlast
        · exact UInt64.lt_trans (hlt p _ (by omega) (by omega)) hlast
  · have hb : ((count == 0) || decide ((nodes.getD (count - 1).toNat default).id_ < id)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [first_or, decide_eq_true_eq] at h
      have h1 : 1 ≤ count.toNat := by omega
      exact hfast (Or.inr (by rw [← toNat_pred count h1]; exact h h1))
    obtain ⟨lo', hi', heq, h1, h2, h3⟩ := seq_lower_loop nodes count.toNat hsz hc hlt id fuel 0 count
      (by simp) (Nat.le_refl _) (by simp) (by intro p hp hps; omega) (by simpa using hf)
    refine ⟨lo', ?_, h1, h2, h3⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, heq,
      Option.bind_some]

/-! ## Opening the node array -/

/-- The loop of `seq_nodes_shift_up`: positions `1..j` of the window receive
their left neighbors, from the top down; `j` is the loop index plus one. -/
theorem seq_nodes_shift_up_loop (nodes : Array SeqNode) (w_lo : Nat) (fuel : Nat) :
    ∀ (j : Nat) (w : Array SeqNode) (k : UInt32), w.size < 2 ^ 32 →
    (k.toNat + 1) % 2 ^ 32 = j → j < w.size → j < fuel →
    ∃ w' k', seq_nodes_shift_up.loop1 nodes w w_lo k fuel = some (nodes, w', k') ∧
      w'.size = w.size ∧
      ∀ p, w'.getD p default = if 1 ≤ p ∧ p ≤ j then w.getD (p - 1) default else w.getD p default := by
  induction fuel with
  | zero => intro j w k _ _ _ hf; omega
  | succ fuel ih =>
    intro j w k hw hk hj hf
    unfold seq_nodes_shift_up.loop1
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

/-- **`seq_nodes_shift_up` moves `nodes[at, count)` up by one.** -/
theorem seq_nodes_shift_up_spec (nodes : Array SeqNode) (at_ count : UInt32) (hs : nodes.size < 2 ^ 32)
    (hat : at_.toNat ≤ count.toNat) (hcount : count.toNat < nodes.size) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ out, seq_nodes_shift_up nodes at_ count fuel = some ((), out) ∧ out.size = nodes.size ∧
      ∀ p, out.getD p default =
        if at_.toNat < p ∧ p ≤ count.toNat then nodes.getD (p - 1) default else nodes.getD p default := by
  unfold seq_nodes_shift_up
  by_cases hlt : at_.toNat < count.toNat
  · have hc1 : decide (at_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
    have hc2 : decide (count < nodes.size.toUInt32) = true :=
      decide_eq_true ((lt_size_iff nodes hs count).mpr hcount)
    have hcount1 := toNat_succ count (by omega)
    have hwsz : (nodes.extract at_.toNat (count + 1).toNat).size = count.toNat + 1 - at_.toNat := by
      rw [hcount1]; simp; omega
    have hw32 := size_toUInt32 (nodes.extract at_.toNat (count + 1).toNat) (by rw [hwsz]; omega)
    have hc3 : decide ((nodes.extract at_.toNat (count + 1).toNat).size.toUInt32 ≥ 2) = true := by
      apply decide_eq_true
      show (2 : UInt32) ≤ _
      rw [UInt32.le_iff_toNat_le, hw32, hwsz]; show 2 ≤ _; omega
    have hk : ((nodes.extract at_.toNat (count + 1).toNat).size.toUInt32 - 2).toNat =
        count.toNat - 1 - at_.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, hw32, hwsz]; show 2 ≤ _; omega), hw32, hwsz]
      show _ - 2 = _; omega
    obtain ⟨w', k', heq, hsz, hread⟩ := seq_nodes_shift_up_loop nodes at_.toNat fuel
      (count.toNat - at_.toNat) (nodes.extract at_.toNat (count + 1).toNat) _
      (by rw [hwsz]; omega) (by rw [hk]; omega) (by rw [hwsz]; omega) (by omega)
    simp only [hc1, hc2, hc3, Bool.and_self, ↓reduceIte, Option.bind_eq_bind, heq, Option.bind_some,
      Option.pure_def]
    have hw' : at_.toNat + w'.size ≤ nodes.size := by rw [hsz, hwsz]; omega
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
    refine ⟨nodes, rfl, rfl, fun p => ?_⟩
    rw [if_neg (by omega)]

/-! ## Closing a column -/

/-- The loop of `seq_words_close`: positions from `i` to the last but one
receive their right neighbors. -/
theorem seq_words_close_loop (items : Array UInt32) (w_lo : Nat) (fuel : Nat) :
    ∀ (w : Array UInt32) (i : UInt32), w.size < 2 ^ 32 → 1 ≤ w.size → i.toNat ≤ w.size - 1 →
    w.size - i.toNat < fuel →
    ∃ w' i', seq_words_close.loop1 items w w_lo i fuel = some (items, w', i') ∧
      w'.size = w.size ∧
      ∀ p, w'.getD p 0 = if i.toNat ≤ p ∧ p < w.size - 1 then w.getD (p + 1) 0 else w.getD p 0 := by
  induction fuel with
  | zero => intro w i _ _ _ hf; omega
  | succ fuel ih =>
    intro w i hw h1 hi hf
    unfold seq_words_close.loop1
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

/-- **`seq_words_close` moves `items[from, end)` down by one word**, onto
`items[from - 1]`; an empty range moves nothing. -/
theorem seq_words_close_spec (items : Array UInt32) (from_ end_ : UInt32) (hs : items.size < 2 ^ 32)
    (h1 : 1 ≤ from_.toNat) (hfe : from_.toNat ≤ end_.toNat) (hes : end_.toNat ≤ items.size)
    (fuel : Nat) (hf : end_.toNat + 1 - from_.toNat < fuel) :
    ∃ out, seq_words_close items from_ end_ fuel = some ((), out) ∧ out.size = items.size ∧
      ∀ p, out.getD p 0 =
        if from_.toNat - 1 ≤ p ∧ p + 1 < end_.toNat ∧ from_.toNat < end_.toNat then items.getD (p + 1) 0
        else items.getD p 0 := by
  unfold seq_words_close
  have hc1 : (from_ != 0) = true := by
    rw [bne_iff_ne]; intro h; rw [h] at h1; exact absurd h1 (by decide)
  have hc4 : decide (end_ ≤ items.size.toUInt32) = true := by
    apply decide_eq_true; rw [UInt32.le_iff_toNat_le, size_toUInt32 items hs]; exact hes
  by_cases hlt : from_.toNat < end_.toNat
  · have hc3 : decide (from_ < end_) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
    have hfrom := toNat_pred from_ h1
    have hwsz : (items.extract (from_ - 1).toNat end_.toNat).size = end_.toNat - (from_.toNat - 1) := by
      rw [hfrom]; simp; omega
    have hw32 := size_toUInt32 (items.extract (from_ - 1).toNat end_.toNat) (by rw [hwsz]; omega)
    have hc5 : decide ((items.extract (from_ - 1).toNat end_.toNat).size.toUInt32 ≥ 1) = true := by
      apply decide_eq_true
      show (1 : UInt32) ≤ _
      rw [UInt32.le_iff_toNat_le, hw32, hwsz]; show 1 ≤ _; omega
    obtain ⟨w', i', heq, hsz, hread⟩ := seq_words_close_loop items (from_ - 1).toNat fuel
      (items.extract (from_ - 1).toNat end_.toNat) 0 (by rw [hwsz]; omega) (by rw [hwsz]; omega)
      (by simp) (by rw [hwsz]; simp; omega)
    simp only [hc1, hc3, hc4, Bool.and_self, ↓reduceIte, hc5, heq, Option.bind_some,
      Option.bind_eq_bind, Option.pure_def]
    have hw' : (from_ - 1).toNat + w'.size ≤ items.size := by rw [hsz, hwsz, hfrom]; omega
    refine ⟨_, rfl, ?_, fun p => ?_⟩
    · rw [window_size _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), window_size _ _ _ hw']
    · rw [getD_window _ _ _ _ _ (by rw [window_size _ _ _ hw']; exact hw'), getD_window _ _ _ _ _ hw']
      rw [hsz, hwsz, hfrom]
      by_cases hp : from_.toNat - 1 ≤ p ∧ p < from_.toNat - 1 + (end_.toNat - (from_.toNat - 1))
      · rw [if_pos hp, hread, hwsz]
        by_cases hp2 : p + 1 < end_.toNat
        · rw [if_pos (by simp; omega), if_pos ⟨hp.1, hp2, hlt⟩,
            getD_extract _ _ _ _ _ hes (by rw [hfrom]; omega), hfrom]
          congr 1; omega
        · rw [if_neg (by simp; omega), if_neg (by omega),
            getD_extract _ _ _ _ _ hes (by rw [hfrom]; omega), hfrom]
          congr 1; omega
      · rw [if_neg hp, if_neg hp, if_neg (by omega)]
  · have hc3 : decide (from_ < end_) = false :=
      decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
    simp only [hc3, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]
    refine ⟨items, rfl, rfl, fun p => ?_⟩
    rw [if_neg (by omega)]

/-! ## The stages of `seq_place` -/

/-- The renumbering pass of `seq_place` over the live window of the order
column. -/
def renumber (index : Array UInt32) (c count at_ : UInt32) (fuel : Nat) : Option (Array UInt32) :=
  (if (decide (at_ < count)) then (do
      let order : Array UInt32 := (index.extract ((SEQ_HEAD + c) - count).toNat (SEQ_HEAD + c).toNat)
      let order_lo : Nat := ((SEQ_HEAD + c) - count).toNat
      let i : UInt32 := (0 : UInt32)
      let (index, order, _) ← seq_place.loop1 index at_ order order_lo i fuel
      let index := ((index.extract 0 order_lo) ++ order ++ (index.extract (order_lo + order.size) index.size))
      pure index)
    else (do
      pure index))

/-- The three words `seq_place` writes into slot `k`. -/
def placedCols (index : Array UInt32) (c k at_ : UInt32) (gone : Bool) (r l : UInt32) : Array UInt32 :=
  ((index.setIfInBounds ((SEQ_HEAD + c) - 1 - k).toNat (if gone then (at_ ||| SEQ_GONE) else at_)).setIfInBounds
    (((SEQ_HEAD + c) + c) - 1 - k).toNat r).setIfInBounds ((((SEQ_HEAD + c) + c) + c) - 1 - k).toNat l

/-- The end of `seq_place`: the block counts and the header. -/
def placeCounts (nodes : Array SeqNode) (index : Array UInt32) (count c k : UInt32) (gone : Bool)
    (fuel : Nat) : Option (Unit × Array SeqNode × Array UInt32) := do
  let ranks : UInt32 := (SEQ_HEAD + ((3 : UInt32) * c))
  let index ← (if ((count % SEQ_BLOCK) == (0 : UInt32)) then (do
      let index := index.setIfInBounds (ranks + (count / SEQ_BLOCK)).toNat (0 : UInt32)
      pure index)
    else (do
      pure index))
  let j : UInt32 := (((k / SEQ_BLOCK) + (1 : UInt32)) * SEQ_BLOCK)
  let (index, _) ← seq_place.loop2 count index c ranks j fuel
  let index ← (if (!gone) then (do
      let index := index.setIfInBounds (ranks + (k / SEQ_BLOCK)).toNat ((index.getD (ranks + (k / SEQ_BLOCK)).toNat (0 : UInt32)) + (1 : UInt32))
      let index := index.setIfInBounds 1 ((index.getD 1 (0 : UInt32)) + (1 : UInt32))
      pure index)
    else (do
      pure index))
  let index := index.setIfInBounds 0 (count + (1 : UInt32))
  pure ((), nodes, index)

/-- `seq_place` as its stages. -/
theorem seq_place_eq (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32) (c k : UInt32)
    (node : SeqNode) (r l : UInt32) (fuel : Nat) :
    seq_place nodes count index c k node r l fuel = (do
      let (at_, nodes) ← seq_lower_span nodes count node.id_ fuel
      let (_, nodes) ← seq_nodes_shift_up nodes at_ count fuel
      let index ← renumber index c count at_ fuel
      let (_, index) ← seq_words_close index ((SEQ_HEAD + c) - count) ((SEQ_HEAD + c) - k) fuel
      let (_, index) ← seq_words_close index (((SEQ_HEAD + c) + c) - count) (((SEQ_HEAD + c) + c) - k) fuel
      let (_, index) ← seq_words_close index ((((SEQ_HEAD + c) + c) + c) - count) ((((SEQ_HEAD + c) + c) + c) - k) fuel
      placeCounts (nodes.setIfInBounds at_.toNat node) (placedCols index c k at_ (isDeleted node) r l)
        count c k (isDeleted node) fuel) := by
  rfl

/-! ## The renumbering pass -/

theorem bump_eq (at_ w : UInt32) :
    w + (if decide ((w &&& SEQ_SLOT) ≥ at_) then (1 : UInt32) else 0) = bump at_.toNat w := by
  unfold bump slotAt
  by_cases h : at_.toNat ≤ (w &&& SEQ_SLOT).toNat
  · rw [if_pos h, if_pos (decide_eq_true (UInt32.le_iff_toNat_le.mpr h))]
  · rw [if_neg h, if_neg (by
      rw [decide_eq_true_eq]; exact fun hx => h (UInt32.le_iff_toNat_le.mp hx)), UInt32.add_zero]

/-- The loop of the renumbering pass: every window word from `i` on is
renumbered. -/
theorem seq_place_loop1 (index : Array UInt32) (at_ : UInt32) (lo : Nat) (fuel : Nat) :
    ∀ (order : Array UInt32) (i : UInt32), order.size < 2 ^ 32 → i.toNat ≤ order.size →
    order.size - i.toNat < fuel →
    ∃ order' i', seq_place.loop1 index at_ order lo i fuel = some (index, order', i') ∧
      order'.size = order.size ∧
      ∀ p, order'.getD p 0 =
        if i.toNat ≤ p ∧ p < order.size then bump at_.toNat (order.getD p 0) else order.getD p 0 := by
  induction fuel with
  | zero => intro order i _ _ hf; omega
  | succ fuel ih =>
    intro order i ho hi hf
    unfold seq_place.loop1
    by_cases hlt : i.toNat < order.size
    · have hc : decide (i < order.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff order ho i).mpr hlt)
      simp only [hc, ↓reduceIte]
      rw [bump_eq]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨order', i', heq, hsz, hread⟩ := ih
        (order.setIfInBounds i.toNat (bump at_.toNat (order.getD i.toNat 0))) (i + 1)
        (by rw [Array.size_setIfInBounds]; exact ho) (by rw [Array.size_setIfInBounds]; omega)
        (by rw [Array.size_setIfInBounds]; omega)
      refine ⟨order', i', heq, by rw [hsz, Array.size_setIfInBounds], fun p => ?_⟩
      rw [hread p, hi1, Array.size_setIfInBounds, getD_set]
      by_cases hp : i.toNat + 1 ≤ p ∧ p < order.size
      · rw [if_pos hp, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hp]
        by_cases hpi : p = i.toNat
        · rw [if_pos ⟨hpi.symm, hlt⟩, if_pos (by omega), hpi]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hc : decide (i < order.size.toUInt32) = false :=
        decide_eq_false (fun h => hlt ((lt_size_iff order ho i).mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨order, i, rfl, rfl, fun p => ?_⟩
      rw [if_neg (by omega)]

/-- **The renumbering pass** renumbers the live window of the order column
and nothing else. When the new node goes last the pass is skipped, and no
live slot names a position at or above the count. -/
theorem renumber_spec (index : Array UInt32) (cw count at_ : UInt32) (hi : index.size < 2 ^ 32)
    (C : Nat) (hcw : cw.toNat = C) (hn : count.toNat ≤ C) (hC : 2 + C ≤ index.size)
    (hat : at_.toNat ≤ count.toNat)
    (hslots : ∀ p, 2 + C - count.toNat ≤ p → p < 2 + C → slotAt (index.getD p 0) < count.toNat)
    (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ i1, renumber index cw count at_ fuel = some i1 ∧ i1.size = index.size ∧
      ∀ p, i1.getD p 0 =
        if 2 + C - count.toNat ≤ p ∧ p < 2 + C then bump at_.toNat (index.getD p 0)
        else index.getD p 0 := by
  unfold renumber
  by_cases hlt : at_.toNat < count.toNat
  · have hc1 : decide (at_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
    have htop : (SEQ_HEAD + cw).toNat = 2 + C := by
      rw [UInt32.toNat_add, hcw]; exact Nat.mod_eq_of_lt (by show 2 + C < 2 ^ 32; omega)
    have hlow : (SEQ_HEAD + cw - count).toNat = 2 + C - count.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, htop]; omega), htop]
    simp only [hc1, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
    rw [htop, hlow]
    have hwsz : (index.extract (2 + C - count.toNat) (2 + C)).size = count.toNat := by
      rw [Array.size_extract]; omega
    obtain ⟨order', i', heq, hsz, hread⟩ := seq_place_loop1 index at_ (2 + C - count.toNat) fuel
      (index.extract (2 + C - count.toNat) (2 + C)) 0 (by rw [hwsz]; omega) (by simp)
      (by rw [hwsz]; simpa using hf)
    rw [heq, Option.bind_some]
    have hw' : 2 + C - count.toNat + order'.size ≤ index.size := by rw [hsz, hwsz]; omega
    refine ⟨_, rfl, window_size _ _ _ hw', fun p => ?_⟩
    rw [getD_window _ _ _ _ _ hw', hsz, hwsz]
    by_cases hp : 2 + C - count.toNat ≤ p ∧ p < 2 + C
    · rw [if_pos (by omega), if_pos hp, hread, hwsz, if_pos (by simp; omega),
        getD_extract _ _ _ _ _ hC (by omega)]
      congr 2; omega
    · rw [if_neg (by omega), if_neg hp]
  · have hc1 : decide (at_ < count) = false :=
      decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    refine ⟨index, rfl, rfl, fun p => ?_⟩
    by_cases hp : 2 + C - count.toNat ≤ p ∧ p < 2 + C
    · rw [if_pos hp]
      have := hslots p hp.1 hp.2
      unfold bump
      rw [if_neg (by omega)]
    · rw [if_neg hp]

/-! ## The block counts -/

/-- What the carry loop moves into block `b` from block `b - 1`: the slot
at the block boundary, when it is visible and the loop reaches it. -/
def carry (g : Nat → Bool) (n B b : Nat) : UInt32 :=
  if B ≤ b ∧ b * 256 ≤ n ∧ g (b * 256) = false then 1 else 0

theorem carry_succ (g : Nat → Bool) (n B b : Nat) (h : b ≠ B) :
    carry g n B b = carry g n (B + 1) b := by
  unfold carry
  have : (B ≤ b ∧ b * 256 ≤ n ∧ g (b * 256) = false) ↔
      (B + 1 ≤ b ∧ b * 256 ≤ n ∧ g (b * 256) = false) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, h2, h3⟩
  by_cases hc : B ≤ b ∧ b * 256 ≤ n ∧ g (b * 256) = false
  · rw [if_pos hc, if_pos (this.mp hc)]
  · rw [if_neg hc, if_neg (fun hx => hc (this.mpr hx))]

theorem carry_lt (g : Nat → Bool) (n B b : Nat) (h : b < B) : carry g n B b = 0 := by
  unfold carry; rw [if_neg (by omega)]

theorem carry_over (g : Nat → Bool) (n B b : Nat) (hB : B ≤ b) (h : n < B * 256) :
    carry g n B b = 0 := by
  unfold carry; rw [if_neg (by omega)]

theorem carry_live (g : Nat → Bool) (n B : Nat) (h : B * 256 ≤ n) (hg : g (B * 256) = false) :
    carry g n B B = 1 := by
  unfold carry; rw [if_pos ⟨Nat.le_refl _, h, hg⟩]

theorem carry_gone (g : Nat → Bool) (n B b : Nat) (hg : ¬ g (B * 256) = false) :
    carry g n B b = carry g n (B + 1) b := by
  by_cases h : b = B
  · subst h
    rw [carry_lt g n (b + 1) b (by omega)]
    unfold carry; rw [if_neg (fun hx => hg hx.2.2)]
  · exact carry_succ g n B b h

/-- The carry loop of `seq_place`, entered at the boundary of block `B`:
each boundary slot up to the count that is visible moves one from the
count of the block before it to the count of its own block. -/
theorem seq_place_loop2 (count cw : UInt32) (C : Nat) (g : Nat → Bool) (hcw : cw.toNat = C)
    (hcount : count.toNat < C) (hC : C < 2 ^ 30) (fuel : Nat) :
    ∀ (B : Nat) (index : Array UInt32) (j : UInt32), j.toNat = B * 256 → 1 ≤ B →
    B ≤ count.toNat / 256 + 1 → 2 + 4 * C ≤ index.size →
    (∀ q, q ≤ count.toNat → slotGone (index.getD (2 + C - 1 - q) 0) = g q) →
    count.toNat / 256 + 1 - B < fuel →
    ∃ index' j', seq_place.loop2 count index cw (SEQ_HEAD + 3 * cw) j fuel = some (index', j') ∧
      index'.size = index.size ∧ (∀ p, p < 2 + 3 * C → index'.getD p 0 = index.getD p 0) ∧
      ∀ b, index'.getD (2 + 3 * C + b) 0 =
        index.getD (2 + 3 * C + b) 0 + carry g count.toNat B b - carry g count.toNat B (b + 1) := by
  induction fuel with
  | zero => intro B index j _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro B index j hj hB1 hB hsz hslot hf
    unfold seq_place.loop2
    by_cases hle : B * 256 ≤ count.toNat
    · have hc : decide (j ≤ count) = true :=
        decide_eq_true (UInt32.le_iff_toNat_le.mpr (by rw [hj]; exact hle))
      simp only [hc, ↓reduceIte, seq_o, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      have haddr : (SEQ_HEAD + cw - 1 - j).toNat = 2 + C - 1 - B * 256 := by
        rw [seqo_toNat cw j (by omega) (by omega), hcw, hj]
      have hrank : (SEQ_HEAD + 3 * cw + j / SEQ_BLOCK).toNat = 2 + 3 * C + B := by
        rw [rank_toNat cw j (by omega) (by omega), hcw, hj, Nat.mul_div_cancel _ (by decide)]
      have hrank1 : (SEQ_HEAD + 3 * cw + j / SEQ_BLOCK - 1).toNat = 2 + 3 * C + B - 1 := by
        rw [toNat_pred _ (by omega), hrank]
      have hj1 : (j + SEQ_BLOCK).toNat = (B + 1) * 256 := by
        rw [UInt32.toNat_add, hj]
        show (B * 256 + 256) % 2 ^ 32 = _
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [haddr, hrank, hrank1]
      have hg := hslot (B * 256) hle
      by_cases hlive : g (B * 256) = false
      · have hb : ((index.getD (2 + C - 1 - B * 256) 0 &&& SEQ_GONE) == 0) = true := by
          rw [hlive] at hg
          unfold slotGone at hg
          simpa using hg
        simp only [hb, ↓reduceIte, Option.bind_some]
        obtain ⟨index', j', heq, hsz', hlow, hrk⟩ := ih (B + 1)
          ((index.setIfInBounds (2 + 3 * C + B - 1) (index.getD (2 + 3 * C + B - 1) 0 - 1)).setIfInBounds
            (2 + 3 * C + B)
            ((index.setIfInBounds (2 + 3 * C + B - 1) (index.getD (2 + 3 * C + B - 1) 0 - 1)).getD
              (2 + 3 * C + B) 0 + 1))
          (j + SEQ_BLOCK) hj1 (by omega) (by omega)
          (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz)
          (by
            intro q hq
            rw [getD_set, if_neg (by omega), getD_set, if_neg (by omega)]
            exact hslot q hq)
          (by omega)
        refine ⟨index', j', heq, by rw [hsz', Array.size_setIfInBounds, Array.size_setIfInBounds],
          fun p hp => ?_, fun b => ?_⟩
        · rw [hlow p hp, getD_set, if_neg (by omega), getD_set, if_neg (by omega)]
        · rw [hrk b, getD_set, getD_set, getD_set, Array.size_setIfInBounds]
          by_cases hbB : b = B
          · subst hbB
            rw [if_pos ⟨rfl, by omega⟩, if_neg (by omega), carry_lt g _ (b + 1) b (by omega),
              carry_live g _ b hle hlive, ← carry_succ g _ b (b + 1) (by omega), UInt32.add_zero]
          · rw [if_neg (by omega)]
            by_cases hb1 : b + 1 = B
            · rw [if_pos ⟨by omega, by omega⟩, carry_lt g _ (B + 1) b (by omega), hb1,
                carry_lt g _ (B + 1) B (by omega), carry_lt g _ B b (by omega),
                carry_live g _ B hle hlive, UInt32.add_zero, UInt32.add_zero, UInt32.sub_zero]
              congr 2; omega
            · rw [if_neg (by omega), ← carry_succ g _ B b hbB, ← carry_succ g _ B (b + 1) hb1]
      · have hb : ((index.getD (2 + C - 1 - B * 256) 0 &&& SEQ_GONE) == 0) = false := by
          have hg' : g (B * 256) = true := by
            cases h : g (B * 256)
            · exact absurd h hlive
            · rfl
          rw [hg'] at hg
          unfold slotGone at hg
          simpa using hg
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        obtain ⟨index', j', heq, hsz', hlow, hrk⟩ := ih (B + 1) index (j + SEQ_BLOCK) hj1 (by omega)
          (by omega) hsz hslot (by omega)
        refine ⟨index', j', heq, hsz', hlow, fun b => ?_⟩
        rw [hrk b, ← carry_gone g _ B b hlive, ← carry_gone g _ B (b + 1) hlive]
    · have hc : decide (j ≤ count) = false :=
        decide_eq_false (fun h => hle (by rw [← hj]; exact UInt32.le_iff_toNat_le.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      refine ⟨index, j, rfl, rfl, fun _ _ => rfl, fun b => ?_⟩
      by_cases hbB : B ≤ b
      · rw [carry_over g _ B b hbB (by omega), carry_over g _ B (b + 1) (by omega) (by omega),
          UInt32.add_zero, UInt32.sub_zero]
      · by_cases hb1 : B ≤ b + 1
        · rw [carry_lt g _ B b (by omega), carry_over g _ B (b + 1) hb1 (by omega),
            UInt32.add_zero, UInt32.sub_zero]
        · rw [carry_lt g _ B b (by omega), carry_lt g _ B (b + 1) (by omega),
            UInt32.add_zero, UInt32.sub_zero]

/-- **The end of `seq_place`**: the header words and the block counts, as
words. The count of block `b` is the old one (0 for a block the new slot
opens), plus what the carry loop moves in, minus what it moves out, plus
one in the block of the new slot when the node is visible. -/
theorem placeCounts_spec (nodes : Array SeqNode) (i : Array UInt32) (count cw k : UInt32)
    (gone : Bool) (C : Nat) (g : Nat → Bool) (hcw : cw.toNat = C) (hcount : count.toNat < C)
    (hC : C < 2 ^ 30) (hsz : 2 + 4 * C ≤ i.size) (hk : k.toNat ≤ count.toNat)
    (hslot : ∀ q, q ≤ count.toNat → slotGone (i.getD (2 + C - 1 - q) 0) = g q) (fuel : Nat)
    (hf : count.toNat / 256 + 1 < fuel) :
    ∃ index', placeCounts nodes i count cw k gone fuel = some ((), nodes, index') ∧
      index'.size = i.size ∧
      (∀ p, 2 ≤ p → p < 2 + 3 * C → index'.getD p 0 = i.getD p 0) ∧
      index'.getD 0 0 = count + 1 ∧
      index'.getD 1 0 = i.getD 1 0 + (if gone then 0 else 1) ∧
      ∀ b, index'.getD (2 + 3 * C + b) 0 =
        (if b * 256 = count.toNat then 0 else i.getD (2 + 3 * C + b) 0) +
          carry g count.toNat (k.toNat / 256 + 1) b - carry g count.toNat (k.toNat / 256 + 1) (b + 1) +
          (if b = k.toNat / 256 ∧ gone = false then 1 else 0) := by
  unfold placeCounts
  have hrc : (SEQ_HEAD + 3 * cw + count / SEQ_BLOCK).toNat = 2 + 3 * C + count.toNat / 256 := by
    rw [rank_toNat cw count (by omega) (by omega), hcw]
  have hrk : (SEQ_HEAD + 3 * cw + k / SEQ_BLOCK).toNat = 2 + 3 * C + k.toNat / 256 := by
    rw [rank_toNat cw k (by omega) (by omega), hcw]
  have hj0 : ((k / SEQ_BLOCK + 1) * SEQ_BLOCK).toNat = (k.toNat / 256 + 1) * 256 := by
    have hd : (k / SEQ_BLOCK).toNat = k.toNat / 256 := by rw [UInt32.toNat_div]; rfl
    rw [UInt32.toNat_mul, toNat_succ _ (by rw [hd]; omega), hd]
    show (k.toNat / 256 + 1) * 256 % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  simp only [Option.pure_def, Option.bind_eq_bind, ite_some, Option.bind_some]
  rw [hrc, hrk]
  obtain ⟨i3, hi3def, hi3sz, hi3⟩ : ∃ i3,
      i3 = (if (count % SEQ_BLOCK == 0) = true then i.setIfInBounds (2 + 3 * C + count.toNat / 256) 0
        else i) ∧ i3.size = i.size ∧
      ∀ p, i3.getD p 0 =
        if p = 2 + 3 * C + count.toNat / 256 ∧ count.toNat % 256 = 0 then 0 else i.getD p 0 := by
    have hmod : (count % SEQ_BLOCK == 0) = true ↔ count.toNat % 256 = 0 := by
      rw [beq_iff_eq]
      constructor
      · intro h
        have := congrArg UInt32.toNat h
        rw [UInt32.toNat_mod] at this
        exact this
      · intro h
        apply UInt32.toNat.inj
        rw [UInt32.toNat_mod]
        exact h
    refine ⟨_, rfl, ?_, fun p => ?_⟩
    · by_cases hm : count.toNat % 256 = 0
      · rw [if_pos (hmod.mpr hm), Array.size_setIfInBounds]
      · rw [if_neg (fun h => hm (hmod.mp h))]
    · by_cases hm : count.toNat % 256 = 0
      · rw [if_pos (hmod.mpr hm), getD_set]
        by_cases hp : p = 2 + 3 * C + count.toNat / 256
        · rw [if_pos ⟨hp.symm, by omega⟩, if_pos ⟨hp, hm⟩]
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (fun h => hm (hmod.mp h)), if_neg (by omega)]
  rw [← hi3def]
  obtain ⟨i4, j', heq, hi4sz, hlow, hr4⟩ := seq_place_loop2 count cw C g hcw hcount hC fuel
    (k.toNat / 256 + 1) i3 _ hj0 (by omega) (by omega) (by rw [hi3sz]; exact hsz)
    (by
      intro q hq
      rw [hi3, if_neg (by omega)]
      exact hslot q hq)
    (by omega)
  rw [heq]
  simp only [Option.bind_some]
  have hbase : ∀ b, i3.getD (2 + 3 * C + b) 0 =
      if b * 256 = count.toNat then 0 else i.getD (2 + 3 * C + b) 0 := by
    intro b
    rw [hi3]
    by_cases hbc : b * 256 = count.toNat
    · rw [if_pos (by omega), if_pos hbc]
    · rw [if_neg (by omega), if_neg hbc]
  cases gone with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hs1 : (i4.setIfInBounds (2 + 3 * C + k.toNat / 256)
        (i4.getD (2 + 3 * C + k.toNat / 256) 0 + 1)).size = i.size := by
      rw [Array.size_setIfInBounds, hi4sz, hi3sz]
    refine ⟨_, rfl, ?_, fun p hp1 hp2 => ?_, ?_, ?_, fun b => ?_⟩
    · rw [Array.size_setIfInBounds, Array.size_setIfInBounds, hs1]
    · rw [getD_set, if_neg (by omega), getD_set, if_neg (by omega), getD_set, if_neg (by omega),
        hlow p hp2, hi3, if_neg (by omega)]
    · rw [getD_set, if_pos ⟨rfl, by rw [Array.size_setIfInBounds, hs1]; omega⟩]
    · rw [getD_set, if_neg (by omega), getD_set, if_pos ⟨rfl, by rw [hs1]; omega⟩, getD_set,
        if_neg (by omega), hlow 1 (by omega), hi3, if_neg (by omega)]
      rfl
    · rw [getD_set, if_neg (by omega), getD_set, if_neg (by omega), getD_set, hi4sz, hi3sz]
      by_cases hbk : b = k.toNat / 256
      · have he : (if b = k.toNat / 256 ∧ True then (1 : UInt32) else 0) = 1 := if_pos ⟨hbk, trivial⟩
        rw [he, if_pos (show 2 + 3 * C + k.toNat / 256 = 2 + 3 * C + b ∧
          2 + 3 * C + k.toNat / 256 < i.size from ⟨by omega, by omega⟩), hbk, hr4, hbase]
      · have he : (if b = k.toNat / 256 ∧ True then (1 : UInt32) else 0) = 0 :=
          if_neg (fun h => hbk h.1)
        rw [he, if_neg (show ¬ (2 + 3 * C + k.toNat / 256 = 2 + 3 * C + b ∧
          2 + 3 * C + k.toNat / 256 < i.size) by omega), hr4 b, hbase b, UInt32.add_zero]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, fun p hp1 hp2 => ?_, ?_, ?_, fun b => ?_⟩
    · rw [Array.size_setIfInBounds, hi4sz, hi3sz]
    · rw [getD_set, if_neg (by omega), hlow p hp2, hi3, if_neg (by omega)]
    · rw [getD_set, if_pos ⟨rfl, by rw [hi4sz, hi3sz]; omega⟩]
    · rw [getD_set, if_neg (by omega), hlow 1 (by omega), hi3, if_neg (by omega), UInt32.add_zero]
    · have he : (if b = k.toNat / 256 ∧ true = false then (1 : UInt32) else 0) = 0 :=
        if_neg (fun h => absurd h.2 (by decide))
      rw [getD_set, if_neg (by omega), hr4 b, hbase b, he, UInt32.add_zero]

/-! ## Counting through the new index -/

theorem liveUpTo_le_self (index : Array UInt32) (m : Nat) : liveUpTo index m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    show liveUpTo index m + (if slotGone (slotWord index m) then 0 else 1) ≤ m + 1
    split <;> omega

/-- The visible slots of an index whose slots from `kk` on moved up by one,
with a new slot `kk` that is deleted exactly when `d`. -/
theorem liveUpTo_placed (index index' : Array UInt32) (kk n : Nat) (d : Bool)
    (hG : ∀ q, q ≤ n → slotGone (slotWord index' q) =
      if q < kk then slotGone (slotWord index q) else if q = kk then d
      else slotGone (slotWord index (q - 1))) :
    ∀ m, m ≤ n + 1 → liveUpTo index' m =
      if m ≤ kk then liveUpTo index m else liveUpTo index (m - 1) + (if d then 0 else 1) := by
  intro m
  induction m with
  | zero => intro _; rw [if_pos (Nat.zero_le _)]; rfl
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have e1 : liveUpTo index' (m + 1) =
        liveUpTo index' m + (if slotGone (slotWord index' m) then 0 else 1) := rfl
    rw [e1, ih', hG m (by omega)]
    by_cases h1 : m < kk
    · rw [if_pos (show m ≤ kk by omega), if_pos h1, if_pos (show m + 1 ≤ kk by omega)]; rfl
    · rw [if_neg (show ¬ m < kk from h1)]
      by_cases h2 : m = kk
      · rw [if_pos h2, if_pos (show m ≤ kk by omega), if_neg (show ¬ m + 1 ≤ kk by omega)]
        rfl
      · rw [if_neg h2, if_neg (show ¬ m ≤ kk by omega), if_neg (show ¬ m + 1 ≤ kk by omega)]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        show liveUpTo index m' + _ + (if slotGone (slotWord index m') then 0 else 1) =
          liveUpTo index m' + (if slotGone (slotWord index m') then 0 else 1) + _
        omega

/-- A carry is the visibility of the slot before the block boundary. -/
theorem carry_toNat (index : Array UInt32) (g : Nat → Bool) (n B b : Nat) (hB : B ≤ b)
    (hb : b * 256 ≤ n) (h1 : 1 ≤ b) (hg : g (b * 256) = slotGone (slotWord index (b * 256 - 1))) :
    (carry g n B b).toNat + liveUpTo index (b * 256 - 1) = liveUpTo index (b * 256) := by
  have hstep : liveUpTo index (b * 256) = liveUpTo index (b * 256 - 1) +
      (if slotGone (slotWord index (b * 256 - 1)) then 0 else 1) := by
    have : b * 256 = (b * 256 - 1) + 1 := by omega
    conv => lhs; rw [this]
    rfl
  unfold carry
  cases hs : slotGone (slotWord index (b * 256 - 1))
  · rw [hs] at hg hstep
    rw [if_pos ⟨hB, hb, hg⟩, hstep]
    show 1 + _ = _ + 1
    omega
  · rw [hs] at hg hstep
    rw [if_neg (fun hx => by have := hx.2.2; rw [hg] at this; exact absurd this (by decide)), hstep]
    show 0 + _ = _ + 0
    omega

theorem ring_toNat (x e1 e2 e3 : UInt32) (T : Nat)
    (h : x.toNat + e1.toNat + e3.toNat = T + e2.toNat)
    (hb : x.toNat + e1.toNat + e3.toNat < 2 ^ 32) : (x + e1 - e2 + e3).toNat = T := by
  have hk : x + e1 - e2 + e3 + e2 = x + e1 + e3 := by
    bv_decide (config := { timeout := 120 })
  have h2 := congrArg UInt32.toNat hk
  rw [UInt32.toNat_add, UInt32.toNat_add (x + e1) e3, UInt32.toNat_add x e1] at h2
  have h3 := (x + e1 - e2 + e3).toNat_lt
  have h4 := e2.toNat_lt
  omega

/-- **The block counts after `seq_place`**: a count that is the old one (0
for a block the new slot opens) with the carries and the new slot applied
is the number of visible slots of its block in the new index. -/
theorem placed_blocks (index index' : Array UInt32) (n kk : Nat) (d : Bool) (hk : kk ≤ n)
    (hn : n < 2 ^ 30)
    (hG : ∀ q, q ≤ n → slotGone (slotWord index' q) =
      if q < kk then slotGone (slotWord index q) else if q = kk then d
      else slotGone (slotWord index (q - 1)))
    (X : Nat → UInt32)
    (hold : ∀ b, b * 256 < n →
      (X b).toNat = liveUpTo index (min n (b * 256 + 256)) - liveUpTo index (b * 256))
    (b : Nat) (hb : b * 256 < n + 1) (g : Nat → Bool)
    (hg : ∀ q, q ≤ n → g q = slotGone (slotWord index' q)) (w' : UInt32)
    (hw : w' = (if b * 256 = n then 0 else X b) + carry g n (kk / 256 + 1) b -
      carry g n (kk / 256 + 1) (b + 1) + (if b = kk / 256 ∧ d = false then 1 else 0)) :
    w'.toNat = liveUpTo index' (min (n + 1) (b * 256 + 256)) - liveUpTo index' (b * 256) := by
  have hL' := liveUpTo_placed index index' kk n d hG
  generalize hv : (if d then 0 else 1 : Nat) = v at hL'
  have hv1 : v ≤ 1 := by rw [← hv]; split <;> omega
  have he3 : (if b = kk / 256 ∧ d = false then (1 : UInt32) else 0).toNat =
      if b = kk / 256 then v else 0 := by
    by_cases h : b = kk / 256
    · cases d
      · rw [if_pos ⟨h, rfl⟩, if_pos h, ← hv]; rfl
      · rw [if_neg (fun hx => absurd hx.2 (by decide)), if_pos h, ← hv]; rfl
    · rw [if_neg (fun hx => h hx.1), if_neg h]; rfl
  have hE3 : (b = kk / 256 ∧ (if b = kk / 256 ∧ d = false then (1 : UInt32) else 0).toNat = v) ∨
      (b ≠ kk / 256 ∧ (if b = kk / 256 ∧ d = false then (1 : UInt32) else 0).toNat = 0) := by
    by_cases h : b = kk / 256
    · left; exact ⟨h, by rw [he3, if_pos h]⟩
    · right; exact ⟨h, by rw [he3, if_neg h]⟩
  have hE1 : (kk / 256 + 1 ≤ b ∧
        (carry g n (kk / 256 + 1) b).toNat + liveUpTo index (b * 256 - 1) = liveUpTo index (b * 256)) ∨
      (b ≤ kk / 256 ∧ (carry g n (kk / 256 + 1) b).toNat = 0) := by
    by_cases h1 : kk / 256 + 1 ≤ b
    · left
      exact ⟨h1, carry_toNat index g n (kk / 256 + 1) b h1 (by omega) (by omega) (by
        rw [hg _ (by omega), hG _ (by omega), if_neg (by omega), if_neg (by omega)])⟩
    · right
      exact ⟨by omega, by rw [carry_lt g n (kk / 256 + 1) b (by omega)]; rfl⟩
  have hE2 : (kk / 256 ≤ b ∧ b * 256 + 256 ≤ n ∧
        (carry g n (kk / 256 + 1) (b + 1)).toNat + liveUpTo index (b * 256 + 255) =
          liveUpTo index (b * 256 + 256)) ∨
      ((b < kk / 256 ∨ n < b * 256 + 256) ∧ (carry g n (kk / 256 + 1) (b + 1)).toNat = 0) := by
    by_cases h2 : kk / 256 ≤ b ∧ b * 256 + 256 ≤ n
    · left
      have := carry_toNat index g n (kk / 256 + 1) (b + 1) (by omega) (by omega) (by omega) (by
        rw [hg _ (by omega), hG _ (by omega), if_neg (by omega), if_neg (by omega)])
      rw [show (b + 1) * 256 - 1 = b * 256 + 255 by omega,
        show (b + 1) * 256 = b * 256 + 256 by omega] at this
      exact ⟨h2.1, h2.2, this⟩
    · right
      refine ⟨by omega, ?_⟩
      unfold carry
      rw [if_neg (fun hx => h2 ⟨by omega, by omega⟩)]
      rfl
  have hm1 := liveUpTo_le index (b * 256 - 1) (b * 256) (by omega)
  have hm2 := liveUpTo_le index (b * 256) (b * 256 + 255) (by omega)
  have hm3 := liveUpTo_le index (b * 256 + 255) (b * 256 + 256) (by omega)
  have hm4 := liveUpTo_le index (b * 256) n (by omega)
  have hm5 := liveUpTo_le_self index n
  have hm6 := liveUpTo_le_self index (b * 256 + 256)
  have hp0 : (b * 256 ≤ kk ∧ liveUpTo index' (b * 256) = liveUpTo index (b * 256)) ∨
      (kk < b * 256 ∧ liveUpTo index' (b * 256) = liveUpTo index (b * 256 - 1) + v) := by
    by_cases h : b * 256 ≤ kk
    · left; exact ⟨h, by rw [hL' _ (by omega), if_pos h]⟩
    · right; exact ⟨by omega, by rw [hL' _ (by omega), if_neg h]⟩
  rw [hw]
  by_cases hbn : b * 256 = n
  · rw [if_pos hbn, Nat.min_eq_left (show n + 1 ≤ b * 256 + 256 by omega)]
    have hT : liveUpTo index' (n + 1) = liveUpTo index n + v := by
      rw [hL' _ (by omega), if_neg (by omega)]; rfl
    have hLn : liveUpTo index (b * 256) = liveUpTo index n := by rw [hbn]
    apply ring_toNat
    · show 0 + _ + _ = _
      omega
    · show 0 + _ + _ < _
      omega
  · rw [if_neg hbn]
    by_cases hA : b * 256 + 256 ≤ n
    · rw [Nat.min_eq_right (show b * 256 + 256 ≤ n + 1 by omega)]
      have hX := hold b (by omega)
      rw [Nat.min_eq_right hA] at hX
      have hp1 : (b * 256 + 256 ≤ kk ∧
            liveUpTo index' (b * 256 + 256) = liveUpTo index (b * 256 + 256)) ∨
          (kk < b * 256 + 256 ∧
            liveUpTo index' (b * 256 + 256) = liveUpTo index (b * 256 + 255) + v) := by
        by_cases h : b * 256 + 256 ≤ kk
        · left; exact ⟨h, by rw [hL' _ (by omega), if_pos h]⟩
        · right; exact ⟨by omega, by rw [hL' _ (by omega), if_neg h]; rfl⟩
      apply ring_toNat
      · omega
      · omega
    · rw [Nat.min_eq_left (show n + 1 ≤ b * 256 + 256 by omega)]
      have hX := hold b (by omega)
      rw [Nat.min_eq_left (show n ≤ b * 256 + 256 by omega)] at hX
      have hT : liveUpTo index' (n + 1) = liveUpTo index n + v := by
        rw [hL' _ (by omega), if_neg (by omega)]; rfl
      apply ring_toNat
      · omega
      · omega

/-! ## `seq_place` -/

theorem slot_small (w : UInt32) (h : w.toNat < 2147483648) :
    slotAt w = w.toNat ∧ slotGone w = false := by
  have hw : w < 2147483648 := UInt32.lt_iff_toNat_lt.mpr h
  have h1 : w &&& SEQ_SLOT = w := by
    unfold SEQ_SLOT
    bv_decide (config := { timeout := 120 })
  have h2 : w &&& SEQ_GONE = 0 := by
    unfold SEQ_GONE
    bv_decide (config := { timeout := 120 })
  unfold slotAt slotGone
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- The words of the index after the three writes into slot `k`. -/
theorem placedCols_getD (i : Array UInt32) (cw k at_ : UInt32) (gone : Bool) (r l : UInt32) (C : Nat)
    (hcw : cw.toNat = C) (hk : k.toNat < C) (hC : C < 2 ^ 30) (hsz : 2 + 3 * C ≤ i.size) (p : Nat) :
    (placedCols i cw k at_ gone r l).getD p 0 =
      if p = 2 + 3 * C - 1 - k.toNat then l
      else if p = 2 + 2 * C - 1 - k.toNat then r
      else if p = 2 + C - 1 - k.toNat then (if gone then at_ ||| SEQ_GONE else at_)
      else i.getD p 0 := by
  unfold placedCols
  rw [seqo_toNat cw k (by omega) (by omega), seqr_toNat cw k (by omega) (by omega),
    seql_toNat cw k (by omega) (by omega), hcw, getD_set, getD_set, getD_set,
    Array.size_setIfInBounds, Array.size_setIfInBounds]
  by_cases h3 : p = 2 + 3 * C - 1 - k.toNat
  · rw [if_pos ⟨h3.symm, by omega⟩, if_pos h3]
  · rw [if_neg (fun h => h3 h.1.symm), if_neg h3]
    by_cases h2 : p = 2 + 2 * C - 1 - k.toNat
    · rw [if_pos ⟨h2.symm, by omega⟩, if_pos h2]
    · rw [if_neg (fun h => h2 h.1.symm), if_neg h2]
      by_cases h1 : p = 2 + C - 1 - k.toNat
      · rw [if_pos ⟨h1.symm, by omega⟩, if_pos h1]
      · rw [if_neg (fun h => h1 h.1.symm), if_neg h1]

theorem placedCols_size (i : Array UInt32) (cw k at_ : UInt32) (gone : Bool) (r l : UInt32) :
    (placedCols i cw k at_ gone r l).size = i.size := by
  unfold placedCols
  rw [Array.size_setIfInBounds, Array.size_setIfInBounds, Array.size_setIfInBounds]

/-- **`seq_place` inserts the node and opens slot `k`.** On a sorted live
prefix that does not hold the node's id, with room for one more node, an
index that satisfies `Indexed` and a slot `k` at or below the count:

* the new node goes to the array position `a` of its id, the nodes below
  `a` stay and the live nodes from `a` on move up by one;
* word 0 of the index is the count plus one, and word 1 grows by one when
  the node is not deleted;
* the slots below `k` keep their three words, with the order word
  renumbered (`bump a`); slot `k` names `a` with the node's deleted bit and
  holds the depths `r` and `l`; slot `q` above `k` holds the words of the
  old slot `q - 1`, renumbered;
* the count of every block is the number of its visible slots. -/
theorem seq_place_spec (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32) (k : UInt32)
    (node : SeqNode) (r l : UInt32) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat < nodes.size) (hcap : nodes.size ≤ cap index)
    (hs : IdSorted (live nodes count)) (hfresh : ¬ Holds (live nodes count) node.id_)
    (hx : Indexed (live nodes count) index) (hk : k.toNat ≤ count.toNat) (fuel : Nat)
    (hf : count.toNat + 2 < fuel) :
    ∃ nodes' index' a, seq_place nodes count index (capWord index) k node r l fuel =
        some ((), nodes', index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧ a ≤ count.toNat ∧
      (∀ p, p < a → idAt nodes p < node.id_) ∧
      (∀ p, a ≤ p → p < count.toNat → node.id_ < idAt nodes p) ∧
      (∀ p, p < a → nodes'.getD p default = nodes.getD p default) ∧
      nodes'.getD a default = node ∧
      (∀ p, a ≤ p → p < count.toNat → nodes'.getD (p + 1) default = nodes.getD p default) ∧
      (index'.getD 0 0).toNat = count.toNat + 1 ∧
      (index'.getD 1 0).toNat = (index.getD 1 0).toNat + (if isDeleted node then 0 else 1) ∧
      (∀ q, q < k.toNat → slotWord index' q = bump a (slotWord index q) ∧
        rWord index' q = rWord index q ∧ lWord index' q = lWord index q) ∧
      slotAt (slotWord index' k.toNat) = a ∧ slotGone (slotWord index' k.toNat) = isDeleted node ∧
      rWord index' k.toNat = r ∧ lWord index' k.toNat = l ∧
      (∀ q, k.toNat < q → q ≤ count.toNat → slotWord index' q = bump a (slotWord index (q - 1)) ∧
        rWord index' q = rWord index (q - 1) ∧ lWord index' q = lWord index (q - 1)) ∧
      (∀ b, b * 256 < count.toNat + 1 → (index'.getD (2 + 3 * cap index + b) 0).toNat =
        liveUpTo index' (min (count.toNat + 1) (b * 256 + 256)) - liveUpTo index' (b * 256)) := by
  have hcle : count.toNat ≤ nodes.size := Nat.le_of_lt hc
  have hL := live_size nodes count hcle
  have hcw := capWord_toNat index hi hx.head
  have hlong := cap_long index (by omega)
  have hC30 : cap index < 2 ^ 30 := by omega
  have hslotlt : ∀ q, q < count.toNat → slotAt (slotWord index q) < count.toNat := by
    intro q hq
    have := (hx.slot q (by rw [hL]; exact hq)).1
    rwa [hL] at this
  have hvis : (index.getD 1 0).toNat ≤ count.toNat := by
    rw [hx.visible, ← liveUpTo_doc _ _ hx.toIndexReads, hL]
    exact liveUpTo_le_self _ _
  -- the nodes
  obtain ⟨at_, hA, hat, hbelow, habove⟩ :=
    seq_lower_span_spec nodes count hn hcle hs node.id_ fuel (by omega)
  obtain ⟨n1, hB, hn1sz, hn1⟩ := seq_nodes_shift_up_spec nodes at_ count hn hat hc fuel (by omega)
  -- the order column renumbered
  obtain ⟨i1, hR, hi1sz, hi1⟩ := renumber_spec index (capWord index) count at_ hi (cap index) hcw
    (by omega) (by omega) hat
    (by
      intro p hp1 hp2
      have := hslotlt (2 + cap index - 1 - p) (by omega)
      unfold slotWord at this
      rwa [show 2 + cap index - 1 - (2 + cap index - 1 - p) = p by omega] at this)
    fuel (by omega)
  -- the three columns opened at `k`
  have hT1 : (SEQ_HEAD + capWord index).toNat = 2 + cap index := by
    rw [UInt32.toNat_add, hcw]; exact Nat.mod_eq_of_lt (by show 2 + cap index < 2 ^ 32; omega)
  have hT2 : (SEQ_HEAD + capWord index + capWord index).toNat = 2 + 2 * cap index := by
    rw [UInt32.toNat_add, hT1, hcw, Nat.mod_eq_of_lt (by omega)]; omega
  have hT3 : (SEQ_HEAD + capWord index + capWord index + capWord index).toNat = 2 + 3 * cap index := by
    rw [UInt32.toNat_add, hT2, hcw, Nat.mod_eq_of_lt (by omega)]; omega
  have hsub : ∀ (base x : UInt32) (M : Nat), base.toNat = M → x.toNat ≤ M →
      (base - x).toNat = M - x.toNat := by
    intro base x M hb hxm
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hb]; exact hxm), hb]
  have hF1 : (SEQ_HEAD + capWord index - count).toNat = 2 + cap index - count.toNat :=
    hsub _ _ _ hT1 (by omega)
  have hE1 : (SEQ_HEAD + capWord index - k).toNat = 2 + cap index - k.toNat :=
    hsub _ _ _ hT1 (by omega)
  have hF2 : (SEQ_HEAD + capWord index + capWord index - count).toNat =
      2 + 2 * cap index - count.toNat := hsub _ _ _ hT2 (by omega)
  have hE2 : (SEQ_HEAD + capWord index + capWord index - k).toNat = 2 + 2 * cap index - k.toNat :=
    hsub _ _ _ hT2 (by omega)
  have hF3 : (SEQ_HEAD + capWord index + capWord index + capWord index - count).toNat =
      2 + 3 * cap index - count.toNat := hsub _ _ _ hT3 (by omega)
  have hE3 : (SEQ_HEAD + capWord index + capWord index + capWord index - k).toNat =
      2 + 3 * cap index - k.toNat := hsub _ _ _ hT3 (by omega)
  obtain ⟨i2, hD1, hi2sz, hi2⟩ := seq_words_close_spec i1 (SEQ_HEAD + capWord index - count)
    (SEQ_HEAD + capWord index - k) (by rw [hi1sz]; exact hi) (by rw [hF1]; omega)
    (by rw [hF1, hE1]; omega) (by rw [hE1, hi1sz]; omega) fuel (by rw [hF1, hE1]; omega)
  rw [hF1, hE1] at hi2
  obtain ⟨i3, hD2, hi3sz, hi3⟩ := seq_words_close_spec i2
    (SEQ_HEAD + capWord index + capWord index - count) (SEQ_HEAD + capWord index + capWord index - k)
    (by rw [hi2sz, hi1sz]; exact hi) (by rw [hF2]; omega)
    (by rw [hF2, hE2]; omega) (by rw [hE2, hi2sz, hi1sz]; omega) fuel (by rw [hF2, hE2]; omega)
  rw [hF2, hE2] at hi3
  obtain ⟨i4, hD3, hi4sz, hi4⟩ := seq_words_close_spec i3
    (SEQ_HEAD + capWord index + capWord index + capWord index - count)
    (SEQ_HEAD + capWord index + capWord index + capWord index - k)
    (by rw [hi3sz, hi2sz, hi1sz]; exact hi) (by rw [hF3]; omega)
    (by rw [hF3, hE3]; omega) (by rw [hE3, hi3sz, hi2sz, hi1sz]; omega) fuel
    (by rw [hF3, hE3]; omega)
  rw [hF3, hE3] at hi4
  have hi4sz' : i4.size = index.size := by rw [hi4sz, hi3sz, hi2sz, hi1sz]
  -- slot `k` written
  have hIg := placedCols_getD i4 (capWord index) k at_ (isDeleted node) r l (cap index) hcw
    (by omega) hC30 (by omega)
  have hIsz := placedCols_size i4 (capWord index) k at_ (isDeleted node) r l
  generalize hIdef : placedCols i4 (capWord index) k at_ (isDeleted node) r l = I at hIg hIsz
  -- the counts
  obtain ⟨index', hP, hsz', hmid, h0, h1, hranks⟩ := placeCounts_spec
    (n1.setIfInBounds at_.toNat node) I count (capWord index) k (isDeleted node) (cap index)
    (fun q => slotGone (I.getD (2 + cap index - 1 - q) 0)) hcw (by omega) hC30
    (by rw [hIsz, hi4sz']; exact hlong) hk (fun q _ => rfl) fuel (by omega)
  have hrun : seq_place nodes count index (capWord index) k node r l fuel =
      some ((), n1.setIfInBounds at_.toNat node, index') := by
    rw [seq_place_eq]
    simp only [Option.bind_eq_bind, hA, Option.bind_some, hB, hR, hD1, hD2, hD3]
    rw [hIdef]
    exact hP
  -- the columns of the result, slot by slot
  have hO : ∀ q, q ≤ count.toNat → I.getD (2 + cap index - 1 - q) 0 =
      if q < k.toNat then bump at_.toNat (slotWord index q)
      else if q = k.toNat then (if isDeleted node then at_ ||| SEQ_GONE else at_)
      else bump at_.toNat (slotWord index (q - 1)) := by
    intro q hq
    rw [hIg, if_neg (by omega), if_neg (by omega)]
    by_cases hqk : q = k.toNat
    · rw [if_pos (by omega), if_neg (show ¬ q < k.toNat by omega), if_pos hqk]
    · rw [if_neg (by omega), hi4, if_neg (by omega), hi3, if_neg (by omega), hi2]
      by_cases hlt : q < k.toNat
      · rw [if_neg (by omega), hi1, if_pos (by omega), if_pos hlt]
        rfl
      · rw [if_pos (by omega), hi1, if_pos (by omega), if_neg hlt, if_neg hqk]
        unfold slotWord
        congr 2; omega
  have hRc : ∀ q, q ≤ count.toNat → I.getD (2 + 2 * cap index - 1 - q) 0 =
      if q < k.toNat then rWord index q else if q = k.toNat then r else rWord index (q - 1) := by
    intro q hq
    rw [hIg, if_neg (by omega)]
    by_cases hqk : q = k.toNat
    · rw [if_pos (by omega), if_neg (by omega), if_pos hqk]
    · rw [if_neg (by omega), if_neg (by omega), hi4, if_neg (by omega), hi3]
      by_cases hlt : q < k.toNat
      · rw [if_neg (by omega), hi2, if_neg (by omega), hi1, if_neg (by omega), if_pos hlt]
        rfl
      · rw [if_pos (by omega), hi2, if_neg (by omega), hi1, if_neg (by omega), if_neg hlt,
          if_neg hqk]
        unfold rWord
        congr 1; omega
  have hLc : ∀ q, q ≤ count.toNat → I.getD (2 + 3 * cap index - 1 - q) 0 =
      if q < k.toNat then lWord index q else if q = k.toNat then l else lWord index (q - 1) := by
    intro q hq
    rw [hIg]
    by_cases hqk : q = k.toNat
    · rw [if_pos (by omega), if_neg (by omega), if_pos hqk]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hi4]
      by_cases hlt : q < k.toNat
      · rw [if_neg (by omega), hi3, if_neg (by omega), hi2, if_neg (by omega), hi1,
          if_neg (by omega), if_pos hlt]
        rfl
      · rw [if_pos (by omega), hi3, if_neg (by omega), hi2, if_neg (by omega), hi1,
          if_neg (by omega), if_neg hlt, if_neg hqk]
        unfold lWord
        congr 1; omega
  have hcap' : cap index' = cap index := by unfold cap; rw [hsz', hIsz, hi4sz']
  have hsw : ∀ q, q ≤ count.toNat → slotWord index' q = I.getD (2 + cap index - 1 - q) 0 := by
    intro q hq
    unfold slotWord
    rw [hcap', hmid _ (by omega) (by omega)]
  have hrw : ∀ q, q ≤ count.toNat → rWord index' q = I.getD (2 + 2 * cap index - 1 - q) 0 := by
    intro q hq
    unfold rWord
    rw [hcap', hmid _ (by omega) (by omega)]
  have hlw : ∀ q, q ≤ count.toNat → lWord index' q = I.getD (2 + 3 * cap index - 1 - q) 0 := by
    intro q hq
    unfold lWord
    rw [hcap', hmid _ (by omega) (by omega)]
  have hsmall := slot_small at_ (by omega)
  have hG : ∀ q, q ≤ count.toNat → slotGone (slotWord index' q) =
      if q < k.toNat then slotGone (slotWord index q) else if q = k.toNat then isDeleted node
      else slotGone (slotWord index (q - 1)) := by
    intro q hq
    rw [hsw q hq, hO q hq]
    by_cases hlt : q < k.toNat
    · rw [if_pos hlt, if_pos hlt, slotGone_bump _ _ (by have := hslotlt q (by omega); omega)]
    · rw [if_neg hlt, if_neg hlt]
      by_cases hqk : q = k.toNat
      · rw [if_pos hqk, if_pos hqk]
        cases isDeleted node
        · exact hsmall.2
        · exact slotGone_gone _
      · rw [if_neg hqk, if_neg hqk,
          slotGone_bump _ _ (by have := hslotlt (q - 1) (by omega); omega)]
  refine ⟨n1.setIfInBounds at_.toNat node, index', at_.toNat, hrun, ?_, ?_, hat, hbelow, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_setIfInBounds, hn1sz]
  · rw [hsz', hIsz, hi4sz']
  · intro p hp1 hp2
    have h1' := habove p hp1 hp2
    have h2 : idAt nodes p ≠ node.id_ := fun he => hfresh ⟨p, by rw [hL]; exact hp2, by
      show ((live nodes count).getD p default).id_ = _
      rw [getD_live _ _ hcle p hp2]; exact he⟩
    rw [UInt64.lt_iff_toNat_lt] at h1' ⊢
    have : (idAt nodes p).toNat ≠ node.id_.toNat := fun he => h2 (UInt64.toNat.inj he)
    omega
  · intro p hp
    rw [getD_set, if_neg (by omega), hn1, if_neg (by omega)]
  · rw [getD_set, if_pos ⟨rfl, by rw [hn1sz]; omega⟩]
  · intro p hp1 hp2
    rw [getD_set, if_neg (by omega), hn1, if_pos ⟨by omega, by omega⟩]
    rfl
  · rw [h0, toNat_succ _ (by omega)]
  · rw [h1, hIg, if_neg (by omega), if_neg (by omega), if_neg (by omega), hi4, if_neg (by omega),
      hi3, if_neg (by omega), hi2, if_neg (by omega), hi1, if_neg (by omega)]
    cases isDeleted node
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toNat_succ _ (by omega)]
    · simp only [↓reduceIte, UInt32.add_zero, Nat.add_zero]
  · intro q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [hsw q (by omega), hO q (by omega), if_pos hq]
    · rw [hrw q (by omega), hRc q (by omega), if_pos hq]
    · rw [hlw q (by omega), hLc q (by omega), if_pos hq]
  · rw [hsw _ hk, hO _ hk, if_neg (Nat.lt_irrefl _), if_pos rfl]
    cases isDeleted node
    · exact hsmall.1
    · show slotAt (at_ ||| SEQ_GONE) = _
      rw [slotAt_gone]; exact hsmall.1
  · rw [hG _ hk, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · rw [hrw _ hk, hRc _ hk, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · rw [hlw _ hk, hLc _ hk, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · intro q hq1 hq2
    refine ⟨?_, ?_, ?_⟩
    · rw [hsw q hq2, hO q hq2, if_neg (by omega), if_neg (by omega)]
    · rw [hrw q hq2, hRc q hq2, if_neg (by omega), if_neg (by omega)]
    · rw [hlw q hq2, hLc q hq2, if_neg (by omega), if_neg (by omega)]
  · intro b hb
    refine placed_blocks index index' count.toNat k.toNat (isDeleted node) hk (by omega) hG
      (fun b => index.getD (2 + 3 * cap index + b) 0) ?_ b hb
      (fun q => slotGone (I.getD (2 + cap index - 1 - q) 0)) (fun q hq => by rw [hsw q hq]) _ ?_
    · intro b' hb'
      have := hx.blocks b' (by rw [hL]; exact hb')
      rwa [hL] at this
    · have hrankI : I.getD (2 + 3 * cap index + b) 0 = index.getD (2 + 3 * cap index + b) 0 := by
        rw [hIg, if_neg (by omega), if_neg (by omega), if_neg (by omega), hi4, if_neg (by omega),
          hi3, if_neg (by omega), hi2, if_neg (by omega), hi1, if_neg (by omega)]
      rw [hranks b, hrankI]

end Oak.Stdlib.Crdt.SeqRefinement
