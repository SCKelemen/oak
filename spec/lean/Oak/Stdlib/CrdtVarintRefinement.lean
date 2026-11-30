import Oak.Stdlib.VarintLaws
import Oak.Stdlib.CrdtMutatorRefinement

/-!
# Oak.Stdlib.CrdtVarintRefinement — the LEB128 integers of the crdt codec

`CrdtCodecLaws.lean` proves the codec's round trip on a hand-written model.
This module is over the extracted `enc_put`, `enc_get` and `enc_size` of
`stdlib/crdt_codec.oak` (`CrdtExtracted.lean`), at any offset, for every
`u64`.

`enc_get` reads a one-byte value itself and hands longer ones to the
`varint` package's `varint_decode`, which the crdt extraction carries as its
own copy. `decode_loop_shift` and `varint_decode_shift` show that the copy
at offset `o` is `Oak.Stdlib.Varint.varint_decode` at offset zero on the
bytes from `o` on, so the offset-zero theorems of `VarintLaws.lean`
(`decode_spec`, `decode_loop_any`, `canonical`) carry over; the lengths and
bytes are that module's `nbytes` and `byteOf`. `enc_put` is the crdt
package's own loop and is proved here directly.

* `enc_get_eq`: `enc_get` is total and, above 11, independent of the fuel;
  `getV src at_` is what it reads.
* `enc_put_spec`: `enc_put` writes the LEB128 encoding at `o`, returns the
  position after it, and leaves every other byte alone.
* `enc_get_encoded`: over bytes that are an encoding of `v` at `o ≠ 0`,
  `enc_get` returns `v` and the position after it.
* `enc_get_canonical`: a read that succeeds consumed exactly the canonical
  (shortest) encoding of the value it returns, inside the source.
* `enc_get_congr`: a read depends only on the bytes it consumes.
* `enc_round_trip`: the three together, with `enc_size`.
* `enc_get_zero`, `enc_put_short`: the two preconditions of the round trip
  are needed (a position that is not zero; room for the encoding).
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.VarintRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

theorem size_loop_eq (fuel : Nat) : ∀ (n : UInt32) (rest : UInt64),
    varint_size.loop1 n rest fuel = Varint.varint_size.loop1 n rest fuel := by
  induction fuel with
  | zero => intro n rest; rfl
  | succ fuel ih =>
    intro n rest
    unfold varint_size.loop1 Varint.varint_size.loop1
    simp only [ih]

/-- The bytes of `src` from `o` on. -/
def sub (src : Array UInt8) (o : Nat) : Array UInt8 := src.extract o src.size

theorem sub_size (src : Array UInt8) (o : Nat) : (sub src o).size = src.size - o := by
  simp [sub]

theorem sub_getD (src : Array UInt8) (o j : Nat) : (sub src o).getD j 0 = src.getD (o + j) 0 := by
  simp only [sub, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases h : o + j < src.size
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), Array.getElem?_eq_none (by omega)]

theorem sub_add (a o : UInt32) (h : o.toNat ≤ a.toNat) : a - o + o = a := by
  apply UInt32.toNat.inj
  rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h)]
  have := a.toNat_lt
  rw [Nat.sub_add_cancel h]; exact Nat.mod_eq_of_lt this

theorem succ_sub (a o : UInt32) : a + 1 - o = a - o + 1 := by
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_add, UInt32.toNat_sub]
  have := a.toNat_lt; have := o.toNat_lt
  show ((2 ^ 32 - o.toNat) + (a.toNat + 1) % 2 ^ 32) % 2 ^ 32 = (((2 ^ 32 - o.toNat) + a.toNat) % 2 ^ 32 + 1) % 2 ^ 32
  omega

theorem decode_loop_shift (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (fuel : Nat) :
    ∀ (value : UInt64) (shift at_ : UInt32) (done failed overlong : Bool),
    o.toNat ≤ at_.toNat → at_.toNat ≤ src.size →
    varint_decode.loop1 src value shift at_ done failed overlong fuel =
      (Varint.varint_decode.loop1 (sub src o.toNat) value shift (at_ - o) done failed overlong fuel).map
        (fun r => (r.1, r.2.1, r.2.2.1 + o, r.2.2.2)) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro value shift at_ done failed overlong ho hle
    have hsubn : (at_ - o).toNat = at_.toNat - o.toNat :=
      UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr ho)
    have hN := size_toUInt32 src hs
    have hN' : ((sub src o.toNat).size.toUInt32).toNat = src.size - o.toNat := by
      rw [size_toUInt32 _ (by rw [sub_size]; omega), sub_size]
    have hcond : decide (at_ - o ≥ (sub src o.toNat).size.toUInt32) = decide (at_ ≥ src.size.toUInt32) := by
      have : (at_ - o ≥ (sub src o.toNat).size.toUInt32) ↔ (at_ ≥ src.size.toUInt32) := by
        show (sub src o.toNat).size.toUInt32 ≤ at_ - o ↔ src.size.toUInt32 ≤ at_
        rw [UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le, hN, hN', hsubn]; omega
      simp [this]
    have hlead : (sub src o.toNat).getD (at_ - o).toNat 0 = src.getD at_.toNat 0 := by
      rw [sub_getD, hsubn]; congr 1; omega
    unfold varint_decode.loop1 Varint.varint_decode.loop1
    rw [hcond, hlead]
    by_cases hrun : ((!done) && (!failed)) = true
    · simp only [hrun, ↓reduceIte]
      by_cases hge : at_ ≥ src.size.toUInt32
      · simp only [hge, decide_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        exact ih _ _ _ _ _ _ ho hle
      · have hlt : at_.toNat < src.size := by
          have : ¬ src.size.toUInt32 ≤ at_ := hge
          rw [UInt32.le_iff_toNat_le, hN] at this; omega
        have h1 := toNat_succ at_ (by omega)
        simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
        generalize (src.getD at_.toNat 0).toUInt32 = lead
        by_cases hg : (shift == 63 && decide (lead > 1)) = true
        · simp only [hg, ↓reduceIte, Option.bind_some]
          exact ih _ _ _ _ _ _ ho hle
        · by_cases hd : (lead &&& 128 == 0) = true
          · simp only [hg, hd, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
            rw [← succ_sub]
            exact ih _ _ _ _ _ _ (by omega) (by omega)
          · simp only [hg, hd, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
            rw [← succ_sub]
            exact ih _ _ _ _ _ _ (by omega) (by omega)
    · simp only [hrun, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.map_some, sub_add at_ o ho]

/-! ## The decoder is total, and fuel beyond what it needs changes nothing -/

theorem decode_loop_stop (src : Array UInt8) (value : UInt64) (shift at_ : UInt32) (done failed overlong : Bool)
    (fuel : Nat) (h : ((!done) && (!failed)) = false) :
    varint_decode.loop1 src value shift at_ done failed overlong (fuel + 1) =
      some (value, shift, at_, done, failed, overlong) := by
  unfold varint_decode.loop1
  simp [h]

theorem decode_loop_mono (src : Array UInt8) (fuel : Nat) :
    ∀ (value : UInt64) (shift at_ : UInt32) (done failed overlong : Bool) r,
    varint_decode.loop1 src value shift at_ done failed overlong fuel = some r →
    varint_decode.loop1 src value shift at_ done failed overlong (fuel + 1) = some r := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [varint_decode.loop1] at h
  | succ fuel ih =>
    intro value shift at_ done failed overlong r h
    unfold varint_decode.loop1 at h ⊢
    by_cases hrun : ((!done) && (!failed)) = true
    · simp only [hrun, ↓reduceIte, Option.bind_eq_bind] at h ⊢
      rcases Option.bind_eq_some_iff.mp h with ⟨s, hs, hrec⟩
      rw [hs]
      simp only [Option.bind_some]
      exact ih _ _ _ _ _ _ _ hrec
    · simp only [hrun, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h

theorem small_and128 (lead : UInt32) (h : ¬ lead > 1) : (lead &&& 128 == 0) = true := by
  have h' : lead.toNat ≤ 1 := by
    have : ¬ (1 : UInt32) < lead := h
    rw [UInt32.lt_iff_toNat_lt] at this
    have h1 : (1 : UInt32).toNat = 1 := rfl
    omega
  rw [beq_iff_eq]
  apply UInt32.toNat.inj
  rw [UInt32.toNat_and]
  have : lead.toNat = 0 ∨ lead.toNat = 1 := by omega
  rcases this with h0 | h0 <;> rw [h0] <;> rfl

theorem decode_loop_total (src : Array UInt8) (fuel : Nat) :
    ∀ (k : Nat) (value : UInt64) (shift at_ : UInt32), k ≤ 9 → shift.toNat = 7 * k → 10 - k < fuel →
    ∃ r, varint_decode.loop1 src value shift at_ false false false fuel = some r := by
  induction fuel with
  | zero => intro k _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro k value shift at_ hk hshift hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold varint_decode.loop1
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
    by_cases hge : at_ ≥ src.size.toUInt32
    · simp only [hge, decide_true, ↓reduceIte, Option.bind_some]
      exact ⟨_, decode_loop_stop _ _ _ _ _ _ _ _ rfl⟩
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      generalize (src.getD at_.toNat 0).toUInt32 = lead
      by_cases hg : (shift == 63 && decide (lead > 1)) = true
      · simp only [hg, ↓reduceIte, Option.bind_some]
        exact ⟨_, decode_loop_stop _ _ _ _ _ _ _ _ rfl⟩
      · by_cases hd : (lead &&& 128 == 0) = true
        · simp only [hg, hd, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
          exact ⟨_, decode_loop_stop _ _ _ _ _ _ _ _ rfl⟩
        · simp only [hg, hd, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
          have hk8 : k ≤ 8 := by
            apply Classical.byContradiction
            intro hn
            have hk9 : k = 9 := by omega
            have h63 : (shift == 63) = true := by
              rw [beq_iff_eq]; apply UInt32.toNat.inj; rw [hshift, hk9]; rfl
            rw [h63, Bool.true_and, decide_eq_true_eq] at hg
            exact hd (small_and128 lead hg)
          have hs7 : (shift + 7).toNat = 7 * (k + 1) := by
            rw [UInt32.toNat_add, hshift, show (7 : UInt32).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
            omega
          exact ih (k + 1) _ _ _ (by omega) hs7 (by omega)

theorem varint_decode_mono (src : Array UInt8) (o : UInt32) (fuel : Nat) (r : Result_VarintValue_VarintError)
    (h : varint_decode src o fuel = some r) : varint_decode src o (fuel + 1) = some r := by
  unfold varint_decode at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  rcases Option.bind_eq_some_iff.mp h with ⟨s, hs, hrec⟩
  rw [decode_loop_mono src fuel _ _ _ _ _ _ _ hs]
  exact hrec

theorem varint_decode_total (src : Array UInt8) (o : UInt32) (fuel : Nat) (hf : 11 ≤ fuel) :
    ∃ r, varint_decode src o fuel = some r := by
  obtain ⟨⟨v, s, a, d, f, ov⟩, hr⟩ := decode_loop_total src fuel 0 0 0 o (by omega) rfl (by omega)
  unfold varint_decode
  simp only [Option.bind_eq_bind, hr, Option.bind_some, Option.pure_def]
  split <;> exact ⟨_, rfl⟩

theorem enc_get_mono (src : Array UInt8) (o : UInt32) (fuel : Nat) (r : VarintValue)
    (h : enc_get src o fuel = some r) : enc_get src o (fuel + 1) = some r := by
  unfold enc_get at h ⊢
  by_cases hc : ((o == 0) || decide (o ≥ src.size.toUInt32)) = true
  · simp only [hc, ↓reduceIte] at h ⊢; exact h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hl : (src.getD o.toNat 0).toUInt32 < 128
    · simp only [hl, decide_true, ↓reduceIte] at h ⊢; exact h
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h ⊢
      cases hv : varint_decode src o fuel with
      | none => simp [hv] at h
      | some x =>
        rw [varint_decode_mono src o fuel x hv]
        rw [hv] at h
        exact h

theorem enc_get_total (src : Array UInt8) (o : UInt32) (fuel : Nat) (hf : 11 ≤ fuel) :
    ∃ r, enc_get src o fuel = some r := by
  unfold enc_get
  by_cases hc : ((o == 0) || decide (o ≥ src.size.toUInt32)) = true
  · simp only [hc, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hl : (src.getD o.toNat 0).toUInt32 < 128
    · simp only [hl, decide_true, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
      obtain ⟨x, hx⟩ := varint_decode_total src o fuel hf
      rw [hx]
      exact ⟨_, rfl⟩

/-- **What `enc_get` reads at `at_`**: the value and the position after it,
or `⟨0, 0⟩` when the read fails. -/
def getV (src : Array UInt8) (at_ : UInt32) : VarintValue := (enc_get src at_ 11).getD default

/-- **`enc_get` is total and does not depend on the fuel** above 11. -/
theorem enc_get_eq (src : Array UInt8) (at_ : UInt32) (fuel : Nat) (hf : 11 ≤ fuel) :
    enc_get src at_ fuel = some (getV src at_) := by
  obtain ⟨r, hr⟩ := enc_get_total src at_ 11 (Nat.le_refl _)
  have hg : getV src at_ = r := by simp [getV, hr]
  rw [hg]
  obtain ⟨d, rfl⟩ : ∃ d, fuel = 11 + d := ⟨fuel - 11, by omega⟩
  induction d with
  | zero => exact hr
  | succ d ih => exact enc_get_mono src at_ (11 + d) r (ih (by omega))

-- `getV` is used through `enc_get_eq` only: unfolding it runs the decoder.
attribute [irreducible] getV

/-! ## The decoder at an offset is the `varint` package's decoder at zero -/

/-- The `varint` package's result as this package's, moved by `o`. -/
def conv (o : UInt32) : Varint.Result_VarintValue_VarintError → Result_VarintValue_VarintError
  | .Ok v => .Ok ⟨v.value, v.next + o⟩
  | .Err .Truncated => .Err .Truncated
  | .Err .Overlong => .Err .Overlong
  | .Err .DestinationTooSmall => .Err .DestinationTooSmall

theorem vloop_bound (s : Array UInt8) (hs : s.size < 2 ^ 32) (fuel : Nat) (hf : 11 < fuel) (v' : UInt64)
    (s' a' : UInt32) (d' ov' : Bool)
    (h : Varint.varint_decode.loop1 s 0 0 0 false false false fuel = some (v', s', a', d', false, ov')) :
    1 ≤ a'.toNat ∧ a'.toNat ≤ s.size := by
  obtain ⟨n, h1, _, h3, h4, _⟩ := Varint.decode_loop_any s hs fuel 0 0 0 0 (by omega) (by simp [Varint.groups])
    (by simp) (by simp) (by intro j hj; omega) (by omega) _ _ _ _ _ _ h rfl
  omega

theorem varint_decode_shift (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (ho : o.toNat < src.size)
    (fuel : Nat) (hf : 11 < fuel) :
    varint_decode src o fuel = (Varint.varint_decode (sub src o.toNat) 0 fuel).map (conv o) := by
  unfold varint_decode Varint.varint_decode
  simp only [Option.bind_eq_bind]
  rw [decode_loop_shift src hs o fuel 0 0 o false false false (Nat.le_refl _) (by omega), UInt32.sub_self]
  cases hr : Varint.varint_decode.loop1 (sub src o.toNat) 0 0 0 false false false fuel with
  | none => rfl
  | some r =>
    obtain ⟨v', s', a', d', f', ov'⟩ := r
    simp only [Option.map_some, Option.bind_some, Option.pure_def]
    cases f' with
    | true => cases ov' <;> simp [conv]
    | false =>
      obtain ⟨h1, h2⟩ := vloop_bound (sub src o.toNat) (by rw [sub_size]; omega) fuel hf v' s' a' d' ov' hr
      rw [sub_size] at h2
      have hao : (a' + o).toNat = a'.toNat + o.toNat := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have ho1 : (o + 1).toNat = o.toNat + 1 := toNat_succ o (by omega)
      have hA : decide (a' + o > o + 1) = decide (a' > (0 : UInt32) + 1) := by
        have : (a' + o > o + 1) ↔ (a' > (0 : UInt32) + 1) := by
          show o + 1 < a' + o ↔ (0 : UInt32) + 1 < a'
          rw [UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, hao, ho1]
          show _ ↔ 1 < a'.toNat
          omega
        simp [this]
      have hB : src.getD (a' + o - 1).toNat 0 = (sub src o.toNat).getD (a' - 1).toNat 0 := by
        rw [sub_getD]
        congr 1
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hao]; show 1 ≤ _; omega),
          UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; show 1 ≤ _; omega), hao]
        show a'.toNat + o.toNat - 1 = o.toNat + (a'.toNat - 1)
        omega
      rw [hA, hB]
      split <;> simp [conv]

theorem vdecode_bound (s : Array UInt8) (hs : s.size < 2 ^ 32) (fuel : Nat) (hf : 11 < fuel) (v : UInt64)
    (n : UInt32) (h : Varint.varint_decode s 0 fuel = some (.Ok ⟨v, n⟩)) : n.toNat ≤ s.size := by
  unfold Varint.varint_decode at h
  cases hr : Varint.varint_decode.loop1 s 0 0 0 false false false fuel with
  | none => simp [hr] at h
  | some r =>
    obtain ⟨v', s', a', d', f', ov'⟩ := r
    simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    cases f' with
    | true => cases ov' <;> simp at h
    | false =>
      have hb := (vloop_bound s hs fuel hf v' s' a' d' ov' hr).2
      split at h
      · simp at h
      · simp at h
        rw [← h.2]; exact hb

theorem ofNat8_toNat (n : Nat) (h : n < 256) : (n.toUInt8).toNat = n := by
  show (UInt8.ofNat n).toNat = n
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem nbytes_small (n : Nat) (h : n < 128) : nbytes n = 1 := by
  unfold nbytes
  rw [Nat.div_eq_of_lt h, Varint.cntN_zero]

theorem ofNat32_toNat (n : Nat) (h : n < 2 ^ 32) : (n.toUInt32).toNat = n := by
  show (UInt32.ofNat n).toNat = n
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-! ## `enc_get` -/

/-- **`enc_get` reads back an encoding.** Where the bytes from `o` on are the
LEB128 encoding of `v`, inside `src`, `enc_get` returns `v` and the position
after the encoding. `o` is not zero: position zero is how `enc_get` reports
a failed read, and it refuses to read there. -/
theorem enc_get_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (ho : o ≠ 0) (v : UInt64)
    (hfit : o.toNat + nbytes v.toNat ≤ src.size)
    (hb : ∀ j, j < nbytes v.toNat → src.getD (o.toNat + j) 0 = (byteOf v.toNat j).toUInt8)
    (fuel : Nat) (hf : 12 ≤ fuel) :
    ∃ nx, enc_get src o fuel = some ⟨v, nx⟩ ∧ nx.toNat = o.toNat + nbytes v.toNat := by
  have hpos := Varint.nbytes_pos v.toNat
  have hten := Varint.nbytes_le_ten v.toNat (UInt64.toNat_lt v)
  have hN := size_toUInt32 src hs
  have hc : ((o == 0) || decide (o ≥ src.size.toUInt32)) = false := by
    have h1 : (o == 0) = false := beq_eq_false_iff_ne.mpr ho
    have h2 : ¬ o ≥ src.size.toUInt32 := by
      show ¬ src.size.toUInt32 ≤ o
      rw [UInt32.le_iff_toNat_le, hN]; omega
    simp [h1, h2]
  have hlead : (src.getD o.toNat 0).toUInt32.toNat = byteOf v.toNat 0 := by
    have := hb 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, Varint.byte_toUInt8_toUInt32_toNat]
  unfold enc_get
  simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  by_cases h1 : nbytes v.toNat = 1
  · have hv : v.toNat < 128 := by have := Varint.lt_pow_nbytes v.toNat; rw [h1] at this; simpa using this
    have hb0 : byteOf v.toNat 0 = v.toNat := by
      unfold byteOf; rw [if_neg (by omega)]; simp; omega
    have hl : (src.getD o.toNat 0).toUInt32 < 128 := by
      rw [UInt32.lt_iff_toNat_lt, hlead, hb0]; exact hv
    simp only [hl, decide_true, ↓reduceIte]
    refine ⟨o + 1, ?_, by rw [toNat_succ o (by omega), h1]⟩
    congr 2
    apply UInt64.toNat.inj
    rw [UInt32.toNat_toUInt64, hlead, hb0]
  · have hb0 : 128 ≤ byteOf v.toNat 0 := by
      unfold byteOf; rw [if_pos (by omega)]; omega
    have hl : ¬ (src.getD o.toNat 0).toUInt32 < 128 := by
      rw [UInt32.lt_iff_toNat_lt, hlead]; show ¬ _ < 128; omega
    simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdec := Varint.decode_spec v (sub src o.toNat) (by rw [sub_size]; omega) (by rw [sub_size]; omega)
      (fun j hj => by rw [sub_getD]; exact hb j hj) fuel (by omega)
    rw [varint_decode_shift src hs o (by omega) fuel (by omega), hdec]
    simp only [Option.map_some, Option.bind_some, conv]
    refine ⟨_, rfl, ?_⟩
    rw [UInt32.toNat_add, ofNat32_toNat _ (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **`enc_get` accepts only the canonical encoding.** A read that succeeds
(the returned position is not zero) started at a position that is not zero,
ended inside `src`, and consumed exactly the LEB128 encoding of the value it
returns: the shortest one, byte for byte. -/
theorem enc_get_canonical (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) (fuel : Nat) (hf : 12 ≤ fuel)
    (r : VarintValue) (h : enc_get src o fuel = some r) (hr : r.next ≠ 0) :
    o ≠ 0 ∧ r.next.toNat = o.toNat + nbytes r.value.toNat ∧ r.next.toNat ≤ src.size ∧
      ∀ j, j < nbytes r.value.toNat → src.getD (o.toNat + j) 0 = (byteOf r.value.toNat j).toUInt8 := by
  have hN := size_toUInt32 src hs
  unfold enc_get at h
  by_cases hc : ((o == 0) || decide (o ≥ src.size.toUInt32)) = true
  · simp only [hc, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.some.injEq] at h
    rw [← h] at hr; exact absurd rfl hr
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
    have ho : o.toNat < src.size := by
      have : ¬ src.size.toUInt32 ≤ o := hc.2
      rw [UInt32.le_iff_toNat_le, hN] at this; omega
    refine ⟨hc.1, ?_⟩
    by_cases hl : (src.getD o.toNat 0).toUInt32 < 128
    · simp only [hl, decide_true, ↓reduceIte, Option.some.injEq] at h
      have hl' : (src.getD o.toNat 0).toNat < 128 := by
        rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32] at hl; exact hl
      rw [← h]
      have hval : ((src.getD o.toNat 0).toUInt32.toUInt64).toNat = (src.getD o.toNat 0).toNat := by
        rw [UInt32.toNat_toUInt64, UInt8.toNat_toUInt32]
      simp only [hval, nbytes_small _ hl']
      refine ⟨toNat_succ o (by omega), by rw [toNat_succ o (by omega)]; omega, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Nat.add_zero]
      apply UInt8.toNat.inj
      rw [ofNat8_toNat _ (Varint.byteOf_lt _ _)]
      unfold byteOf
      rw [nbytes_small _ hl', if_neg (by omega), Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hl']
      rfl
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [varint_decode_shift src hs o ho fuel (by omega)] at h
      cases hv : Varint.varint_decode (sub src o.toNat) 0 fuel with
      | none => simp [hv] at h
      | some x =>
        have hsub : (sub src o.toNat).size < 2 ^ 32 := by rw [sub_size]; omega
        cases x with
        | Err e =>
          rw [hv] at h
          cases e <;> simp [conv] at h <;> (rw [← h] at hr; exact absurd rfl hr)
        | Ok w =>
          rw [hv] at h
          simp only [Option.map_some, Option.bind_some, conv, Option.some.injEq] at h
          have hbound := vdecode_bound (sub src o.toNat) hsub fuel (by omega) w.value w.next hv
          rw [sub_size] at hbound
          obtain ⟨dst', henc, hget⟩ := Varint.canonical (sub src o.toNat) (Array.replicate 10 0) hsub (by simp)
            (by simp) fuel (by omega) w.value w.next hv
          obtain ⟨dst2, henc2, _, hget2⟩ := Varint.encode_spec w.value (Array.replicate 10 0) (by simp) (by simp)
            fuel (by omega)
          rw [henc] at henc2
          simp only [Option.some.injEq, Prod.mk.injEq, Varint.Result_u32_VarintError.Ok.injEq] at henc2
          obtain ⟨hnx, hd⟩ := henc2
          have hten := Varint.nbytes_le_ten w.value.toNat (UInt64.toNat_lt w.value)
          have hnn : w.next.toNat = nbytes w.value.toNat := by rw [hnx, ofNat32_toNat _ (by omega)]
          rw [← h]
          show (w.next + o).toNat = o.toNat + nbytes w.value.toNat ∧ (w.next + o).toNat ≤ src.size ∧
            ∀ j, j < nbytes w.value.toNat → src.getD (o.toNat + j) 0 = (byteOf w.value.toNat j).toUInt8
          refine ⟨?_, ?_, fun j hj => ?_⟩
          · rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [← sub_getD, ← hget j (by omega), hd, hget2 j, if_pos hj]

/-- `enc_get` depends only on the bytes it consumes: bytes that agree with a
successful read's from its start to its end read the same. -/
theorem enc_get_congr (src src' : Array UInt8) (hs : src.size < 2 ^ 32) (hs' : src'.size < 2 ^ 32) (o : UInt32)
    (fuel : Nat) (hf : 12 ≤ fuel) (r : VarintValue) (h : enc_get src o fuel = some r) (hr : r.next ≠ 0)
    (hsz : r.next.toNat ≤ src'.size)
    (hsame : ∀ j, o.toNat ≤ j → j < r.next.toNat → src'.getD j 0 = src.getD j 0) :
    enc_get src' o fuel = some r := by
  obtain ⟨ho, hn, _, hb⟩ := enc_get_canonical src hs o fuel hf r h hr
  obtain ⟨nx, hget, hnx⟩ := enc_get_encoded src' hs' o ho r.value (by omega)
    (fun j hj => by rw [hsame _ (by omega) (by omega)]; exact hb j hj) fuel hf
  rw [hget]
  congr 1
  cases r with
  | mk value next =>
    simp only [VarintValue.mk.injEq, true_and]
    exact UInt32.toNat.inj (by rw [hnx, hn])

/-! ## `enc_size` and `enc_put` -/

/-- **`enc_size` is the LEB128 length.** -/
theorem enc_size_spec (v : UInt64) (fuel : Nat) (hf : 10 ≤ fuel) :
    ∃ n : UInt64, enc_size v fuel = some n ∧ n.toNat = nbytes v.toNat := by
  have hten := Varint.nbytes_le_ten v.toNat (UInt64.toNat_lt v)
  have heq : varint_size v fuel = Varint.varint_size v fuel := by
    unfold varint_size Varint.varint_size
    simp only [size_loop_eq]
  unfold enc_size
  rw [heq, Varint.varint_size_spec v fuel (by omega)]
  exact ⟨_, rfl, by rw [UInt32.toNat_toUInt64, ofNat32_toNat _ (by omega)]⟩

theorem put_cond (rest : UInt64) (v k : Nat) (hrest : rest.toNat = v / 128 ^ k) :
    rest ≥ 128 ↔ k + 1 < nbytes v := by
  show (128 : UInt64) ≤ rest ↔ _
  rw [UInt64.le_iff_toNat_le, hrest, show (128 : UInt64).toNat = 128 from rfl]
  have h := Varint.div_pow_ne_zero_iff v (k + 1) (by omega)
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at h
  omega

theorem put_byte_cont (rest : UInt64) (v k : Nat) (hrest : rest.toNat = v / 128 ^ k) (hk : k + 1 < nbytes v) :
    ((rest &&& 127) ||| 128).toUInt8 = (byteOf v k).toUInt8 := by
  apply UInt8.toNat.inj
  have hm := Nat.mod_lt (v / 128 ^ k) (by decide : 0 < 128)
  have h127 : (rest &&& 127).toNat = v / 128 ^ k % 128 := by
    rw [UInt64.toNat_and, hrest]
    have : (127 : UInt64).toNat = 2 ^ 7 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hor := Varint.or128_byte ⟨v / 128 ^ k % 128, hm⟩
  simp only at hor
  rw [UInt64.toNat_toUInt8, UInt64.toNat_or, h127, show (128 : UInt64).toNat = 128 from rfl, hor,
    ofNat8_toNat _ (Varint.byteOf_lt _ _)]
  unfold byteOf
  rw [if_pos hk]
  omega

theorem put_byte_last (rest : UInt64) (v k : Nat) (hrest : rest.toNat = v / 128 ^ k) (hk : k + 1 = nbytes v) :
    rest.toUInt8 = (byteOf v k).toUInt8 := by
  apply UInt8.toNat.inj
  have hlt : v / 128 ^ k < 128 := by
    have := Varint.lt_pow_nbytes v
    rw [← hk, Nat.pow_succ'] at this
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr this
  rw [UInt64.toNat_toUInt8, hrest, ofNat8_toNat _ (Varint.byteOf_lt _ _)]
  unfold byteOf
  rw [if_neg (by omega)]
  omega

/-- The loop of `enc_put`: from group `k`, it writes the bytes with a
continuation bit and stops at the last group. -/
theorem put_loop (v : UInt64) (o : UInt32) (fuel : Nat) :
    ∀ (dst : Array UInt8) (i : UInt32) (rest : UInt64) (k : Nat), i.toNat = o.toNat + k →
    k < nbytes v.toNat → rest.toNat = v.toNat / 128 ^ k → o.toNat + nbytes v.toNat ≤ dst.size →
    dst.size < 2 ^ 32 → nbytes v.toNat - k ≤ fuel →
    ∃ dst' rest' i', enc_put.loop1 dst rest i fuel = some (dst', rest', i') ∧ dst'.size = dst.size ∧
      i'.toNat + 1 = o.toNat + nbytes v.toNat ∧ rest'.toNat = v.toNat / 128 ^ (nbytes v.toNat - 1) ∧
      ∀ j, dst'.getD j 0 = if o.toNat + k ≤ j ∧ j + 1 < o.toNat + nbytes v.toNat
        then (byteOf v.toNat (j - o.toNat)).toUInt8 else dst.getD j 0 := by
  induction fuel with
  | zero => intro dst i rest k _ hk _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i rest k hi hk hrest hfit hs hf
    unfold enc_put.loop1
    by_cases hc : k + 1 < nbytes v.toNat
    · have hcd : decide (rest ≥ 128) = true := decide_eq_true ((put_cond rest v.toNat k hrest).mpr hc)
      simp only [hcd, ↓reduceIte]
      rw [put_byte_cont rest v.toNat k hrest hc]
      have hrest' : (rest >>> 7).toNat = v.toNat / 128 ^ (k + 1) := by
        rw [Varint.shiftRight7_toNat, hrest, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      obtain ⟨dst', rest', i', heq, hsz, hi', hr', hread⟩ := ih
        (dst.setIfInBounds i.toNat (byteOf v.toNat k).toUInt8) (i + 1) (rest >>> 7) (k + 1)
        (by rw [toNat_succ i (by omega)]; omega) hc hrest' (by rw [Array.size_setIfInBounds]; exact hfit)
        (by rw [Array.size_setIfInBounds]; exact hs) (by omega)
      refine ⟨dst', rest', i', heq, by rw [hsz, Array.size_setIfInBounds], hi', hr', fun j => ?_⟩
      rw [hread j, getD_set]
      by_cases hj : o.toNat + (k + 1) ≤ j ∧ j + 1 < o.toNat + nbytes v.toNat
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj]
        by_cases hji : i.toNat = j
        · rw [if_pos ⟨hji, by omega⟩, if_pos (by omega)]
          congr 2; omega
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hcd : decide (rest ≥ 128) = false :=
        decide_eq_false (fun hh => hc ((put_cond rest v.toNat k hrest).mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      have hkn : k = nbytes v.toNat - 1 := by omega
      refine ⟨dst, rest, i, rfl, rfl, by omega, by rw [← hkn]; exact hrest, fun j => ?_⟩
      rw [if_neg (by omega)]

/-- **What `enc_put` writes.** Where the encoding fits `dst` from `o` on,
`enc_put` returns the position after it, writes the LEB128 encoding of `v`
there, and leaves every other byte as it was. The fit is the caller's to
check (the encoders compare `enc_size` with the destination first). -/
theorem enc_put_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (o : UInt32) (v : UInt64)
    (hfit : o.toNat + nbytes v.toNat ≤ dst.size) (fuel : Nat) (hf : 10 ≤ fuel) :
    ∃ nx dst', enc_put dst o v fuel = some (nx, dst') ∧ nx.toNat = o.toNat + nbytes v.toNat ∧
      dst'.size = dst.size ∧
      ∀ j, dst'.getD j 0 = if o.toNat ≤ j ∧ j < o.toNat + nbytes v.toNat
        then (byteOf v.toNat (j - o.toNat)).toUInt8 else dst.getD j 0 := by
  have hpos := Varint.nbytes_pos v.toNat
  have hten := Varint.nbytes_le_ten v.toNat (UInt64.toNat_lt v)
  obtain ⟨dst1, rest1, i1, hl, hsz, hi1, hr1, hread⟩ := put_loop v o fuel dst o v 0 rfl (by omega)
    (by rw [Nat.pow_zero, Nat.div_one]) hfit hs (by omega)
  unfold enc_put
  simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [put_byte_last rest1 v.toNat (nbytes v.toNat - 1) hr1 (by omega)]
  refine ⟨_, _, rfl, by rw [toNat_succ i1 (by omega)]; exact hi1, by rw [Array.size_setIfInBounds, hsz],
    fun j => ?_⟩
  rw [getD_set, hread j]
  by_cases hji : i1.toNat = j
  · rw [if_pos ⟨hji, by omega⟩, if_pos (by omega)]
    congr 2; omega
  · rw [if_neg (by omega)]
    by_cases hj : o.toNat ≤ j ∧ j < o.toNat + nbytes v.toNat
    · rw [if_pos hj, if_pos (by omega)]
    · rw [if_neg hj, if_neg (by omega)]

/-- **The round trip at any offset.** For a position `o` that is not zero
and a destination that holds the encoding from `o` on: what `enc_put`
writes, `enc_get` reads back at `o` as the same value and the same end; the
end is `o` plus the LEB128 length, which is what `enc_size` reports; and the
bytes before `o` and from the end on are untouched. -/
theorem enc_round_trip (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (o : UInt32) (ho : o ≠ 0) (v : UInt64)
    (hfit : o.toNat + nbytes v.toNat ≤ dst.size) (fuel : Nat) (hf : 12 ≤ fuel) :
    ∃ nx dst', enc_put dst o v fuel = some (nx, dst') ∧ enc_get dst' o fuel = some ⟨v, nx⟩ ∧
      nx.toNat = o.toNat + nbytes v.toNat ∧ dst'.size = dst.size ∧
      (∀ j, j < o.toNat ∨ nx.toNat ≤ j → dst'.getD j 0 = dst.getD j 0) ∧
      ∃ n : UInt64, enc_size v fuel = some n ∧ n.toNat = nbytes v.toNat := by
  obtain ⟨nx, dst', hput, hnx, hsz, hread⟩ := enc_put_spec dst hs o v hfit fuel (by omega)
  obtain ⟨nx', hget, hnx'⟩ := enc_get_encoded dst' (by rw [hsz]; exact hs) o ho v (by rw [hsz]; exact hfit)
    (fun j hj => by rw [hread, if_pos (by omega)]; congr 2; omega) fuel hf
  have : nx' = nx := UInt32.toNat.inj (by rw [hnx, hnx'])
  subst this
  exact ⟨nx', dst', hput, hget, hnx, hsz, fun j hj => by rw [hread j, if_neg (by omega)],
    enc_size_spec v fuel (by omega)⟩

/-- **Position zero does not round-trip.** `enc_get` refuses to read at
position zero whatever is there, so a value written at zero cannot be read
back. Every caller writes after the two-byte header. -/
theorem enc_get_zero (src : Array UInt8) (fuel : Nat) : enc_get src 0 fuel = some ⟨0, 0⟩ := by
  unfold enc_get
  simp

/-- A value written without room is not read back: `enc_put` of 300 at
position 1 of a two-byte destination writes one byte of the two, and
`enc_get` then fails. -/
theorem enc_put_short :
    (enc_put #[0, 0] 1 300 12).bind (fun p => enc_get p.2 1 12) = some ⟨0, 0⟩ := by decide +kernel

end Oak.Stdlib.Crdt.VarintRefinement
