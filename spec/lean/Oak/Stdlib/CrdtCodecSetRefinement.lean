import Oak.Stdlib.CrdtCodecWordsRefinement

/-!
# Oak.Stdlib.CrdtCodecSetRefinement — the G-Set codec

Continues `CrdtCodecWordsRefinement.lean` over the extracted `gset_size`,
`gset_put`, `gset_encode`, `gset_scan`, `gset_fill` and `gset_decode` of
`stdlib/crdt_codec.oak`, for every input of `u32` length. A 2P-Set is two
G-Sets and is encoded as the two of them.

* `encGSet`: the byte model — the header, the count, then the first
  element and each later element as its difference from the one before it
  minus one (`ggaps`; `gsums` is the inverse, `gsums_ggaps`,
  `ggaps_gsums`).
* `gset_size_spec`, `gset_put_spec`, `gset_encode_spec`: every outcome of
  `gset_encode` — `Err(.Invalid)` for an array that is not strictly
  increasing, `Err(.Full)` for a short destination, both with the
  destination as it was, otherwise the canonical bytes from position 0
  and nothing after them.
* `gscan_loop`, `GScan`: the loop of `gset_scan` returns for every input
  and accepts exactly when every read succeeds and every gap after the
  first fits (`gapFits`: the next element does not pass `2^64 - 1`).
* `gset_scan_spec`: **the scan is total, and what it accepts is byte for
  byte the canonical encoding of the set it holds, which is strictly
  increasing.** `gset_scan_encoded`: it accepts every canonical encoding
  of a strictly increasing set.
* `gset_fill_spec`, `gset_decode_spec`: every outcome of `gset_decode`.
* `gset_encode_decode`: `decode(encode(s)) = s` through the extracted
  functions.

Not here: the LWW-Element-Set (`lwwset_*`), whose loops have this shape
with three integers per element (`CrdtCodecLwwSetRefinement.lean`), and
the sequence (`seq_*`).
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.CodecRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.SyncRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## The G-Set: the bytes -/

/-- A sorted set as the codec writes it: the first element, then each
difference from the element before it, minus one. -/
def ggaps : Bool → UInt64 → List UInt64 → List UInt64
  | _, _, [] => []
  | first, prev, x :: xs => (if first then x else x - prev - 1) :: ggaps false x xs

/-- The elements the codec reads: the running sum of the gaps. -/
def gsums : Bool → UInt64 → List UInt64 → List UInt64
  | _, _, [] => []
  | first, prev, g :: gs =>
    (if first then g else prev + g + 1) :: gsums false (if first then g else prev + g + 1) gs

theorem ggaps_length (xs : List UInt64) : ∀ f p, (ggaps f p xs).length = xs.length := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro f p; simp [ggaps, ih]

theorem gsums_length (gs : List UInt64) : ∀ f p, (gsums f p gs).length = gs.length := by
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih => intro f p; simp [gsums, ih]

theorem gap_back (p x : UInt64) : p + (x - p - 1) + 1 = x := by
  rw [UInt64.add_assoc, UInt64.sub_add_cancel, UInt64.add_comm, UInt64.sub_add_cancel]

theorem gap_forth (p g : UInt64) : p + g + 1 - p - 1 = g := by
  rw [UInt64.add_assoc, UInt64.add_comm, UInt64.add_sub_cancel, UInt64.add_sub_cancel]

theorem gsums_ggaps (xs : List UInt64) : ∀ f p, gsums f p (ggaps f p xs) = xs := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro f p
    cases f with
    | true => simp only [ggaps, gsums, ↓reduceIte, ih]
    | false => simp only [ggaps, gsums, Bool.false_eq_true, ↓reduceIte, gap_back, ih]

theorem ggaps_gsums (gs : List UInt64) : ∀ f p, ggaps f p (gsums f p gs) = gs := by
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
    intro f p
    cases f with
    | true => simp only [gsums, ggaps, ↓reduceIte, ih]
    | false => simp only [gsums, ggaps, Bool.false_eq_true, ↓reduceIte, gap_forth, ih]

/-- **The canonical bytes of a G-Set**: the header, the count, the gaps. -/
def encGSet (items : List UInt64) : List UInt8 :=
  [1, 6] ++ encV (UInt64.ofNat items.length) ++ (ggaps true 0 items).flatMap encV

theorem encGSet_length (items : List UInt64) : (encGSet items).length =
    2 + (encV (UInt64.ofNat items.length)).length + ((ggaps true 0 items).flatMap encV).length := by
  simp [encGSet]; omega

/-- The gap the codec writes at position `i`. -/
def gapN (items : Array UInt64) (i : Nat) : UInt64 :=
  if i = 0 then items.getD 0 0 else items.getD i 0 - items.getD (i - 1) 0 - 1

/-- The bytes of the gaps from position `i` on. -/
def gapBytes (items : Array UInt64) (i : Nat) : List UInt8 :=
  (ggaps (decide (i = 0)) (items.getD (i - 1) 0) (items.toList.drop i)).flatMap encV

theorem gapBytes_end (items : Array UInt64) (i : Nat) (h : items.size ≤ i) : gapBytes items i = [] := by
  unfold gapBytes
  rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem gapBytes_step (items : Array UInt64) (i : Nat) (h : i < items.size) :
    gapBytes items i = encV (gapN items i) ++ gapBytes items (i + 1) := by
  unfold gapBytes gapN
  rw [drop_cons_getD items i 0 h]
  by_cases hz : i = 0
  · subst hz; simp [ggaps]
  · simp [ggaps, hz]

theorem gapBytes_zero (items : Array UInt64) : gapBytes items 0 = (ggaps true 0 items.toList).flatMap encV := by
  simp [gapBytes]
  cases items.toList with
  | nil => rfl
  | cons x xs => simp [ggaps]

theorem gap_val (items : Array UInt64) (i : UInt32) :
    (if (i == 0) = true then items.getD i.toNat 0
      else items.getD i.toNat 0 - items.getD (i - 1).toNat 0 - 1) = gapN items i.toNat := by
  have h0 : (0 : UInt32).toNat = 0 := rfl
  by_cases hz : i = 0
  · subst hz; simp [gapN, h0]
  · have hpos : 1 ≤ i.toNat := by
      apply Nat.pos_of_ne_zero
      intro h; exact hz (UInt32.toNat.inj h)
    have hb : (i == 0) = false := beq_false_of_ne hz
    simp only [hb, Bool.false_eq_true, ↓reduceIte, gapN, toNat_pred i hpos]
    rw [if_neg (by omega)]

theorem gsize_loop (items : Array UInt64) (fuel : Nat) :
    ∀ (size : UInt64) (i : UInt32), i.toNat ≤ items.size → items.size < 2 ^ 32 →
    size.toNat + 10 * (items.size - i.toNat) < 2 ^ 64 → (items.size - i.toNat) + 10 < fuel →
    ∃ size' i', gset_size.loop1 items size i fuel = some (size', i') ∧
      size'.toNat = size.toNat + (gapBytes items i.toNat).length := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro size i hi hws hsz hf
    unfold gset_size.loop1
    by_cases hc : i.toNat < items.size
    · have hcd : decide (i < items.size.toUInt32) = true := decide_eq_true ((lt_size_iff items hws i).mpr hc)
      obtain ⟨r1, e1, h1⟩ := enc_size_spec (gapN items i.toNat) fuel (by omega)
      rw [← encV_length] at h1
      have hle := encV_le (gapN items i.toNat)
      have hi1 := toNat_succ i (by omega)
      have hnew : (size + r1).toNat = size.toNat + (encV (gapN items i.toNat)).length := by
        rw [UInt64.toNat_add]; omega
      obtain ⟨size', i', e2, h2⟩ := ih (size + r1) (i + 1) (by omega) hws (by omega) (by omega)
      simp only [hcd, ↓reduceIte, gap_val, e1, e2, Option.bind_eq_bind, Option.bind_some]
      refine ⟨size', i', rfl, ?_⟩
      rw [h2, hnew, hi1, gapBytes_step items i.toNat hc, List.length_append]; omega
    · have hcd : decide (i < items.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff items hws i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨size, i, rfl, ?_⟩
      rw [gapBytes_end items i.toNat (by omega)]; rfl

/-- **`gset_size` is the length of the canonical bytes.** -/
theorem gset_size_spec (items : Array UInt64) (hws : items.size < 2 ^ 32) (fuel : Nat)
    (hf : items.size + 11 ≤ fuel) :
    ∃ n, gset_size items fuel = some n ∧ n.toNat = (encGSet items.toList).length := by
  obtain ⟨r1, e1, h1⟩ := enc_size_spec items.size.toUInt32.toUInt64 fuel (by omega)
  rw [← encV_length] at h1
  have t1 := encV_le items.size.toUInt32.toUInt64
  have h2' : ENC_HEAD.toUInt64.toNat = 2 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have hS : (ENC_HEAD.toUInt64 + r1).toNat = 2 + (encV items.size.toUInt32.toUInt64).length := by
    rw [UInt64.toNat_add, h2']; omega
  obtain ⟨n, i', e2, h2⟩ := gsize_loop items fuel _ 0 (by simp) hws (by rw [hS, h00]; omega)
    (by rw [h00]; omega)
  unfold gset_size
  simp only [e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n, rfl, ?_⟩
  rw [h2, hS, h00, gapBytes_zero, encGSet_length, ← cnt_eq items hws]

theorem gput_loop (items : Array UInt64) (fuel : Nat) :
    ∀ (dst : Array UInt8) (at_ i : UInt32), i.toNat ≤ items.size → items.size < 2 ^ 32 →
    at_.toNat + (gapBytes items i.toNat).length ≤ dst.size → dst.size < 2 ^ 32 →
    (items.size - i.toNat) + 10 < fuel →
    ∃ dst' at' i', gset_put.loop1 dst items at_ i fuel = some (dst', at', i') ∧
      at'.toNat = at_.toNat + (gapBytes items i.toNat).length ∧
      Wrote dst dst' at_.toNat (gapBytes items i.toNat) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst at_ i hi hws hfit hs hf
    unfold gset_put.loop1
    by_cases hc : i.toNat < items.size
    · have hcd : decide (i < items.size.toUInt32) = true := decide_eq_true ((lt_size_iff items hws i).mpr hc)
      have hi1 := toNat_succ i (by omega)
      rw [gapBytes_step items i.toNat hc, List.length_append] at hfit ⊢
      obtain ⟨nx, d1, e1, hnx, w1⟩ := enc_put_wrote dst hs at_ (gapN items i.toNat) (by omega) fuel (by omega)
      obtain ⟨dst', at', i', e2, hat', w2⟩ := ih d1 nx (i + 1) (by omega) hws (by rw [w1.1, hi1]; omega)
        (by rw [w1.1]; exact hs) (by omega)
      rw [hi1] at hat' w2
      simp only [hcd, ↓reduceIte, gap_val, e1, e2, Option.bind_eq_bind, Option.bind_some]
      exact ⟨dst', at', i', rfl, by omega, w1.trans w2 hnx⟩
    · have hcd : decide (i < items.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff items hws i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      rw [gapBytes_end items i.toNat (by omega)] at hfit ⊢
      exact ⟨dst, at_, i, rfl, rfl, Wrote.refl dst _ (by simpa using hfit)⟩

/-- **What `gset_put` writes**: where they fit, exactly the canonical bytes
from position 0, and nothing after them. -/
theorem gset_put_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (items : Array UInt64)
    (hws : items.size < 2 ^ 32) (hfit : (encGSet items.toList).length ≤ dst.size) (fuel : Nat)
    (hf : items.size + 12 ≤ fuel) :
    ∃ nx dst', gset_put dst items fuel = some (nx, dst') ∧ nx.toNat = (encGSet items.toList).length ∧
      Wrote dst dst' 0 (encGSet items.toList) := by
  rw [encGSet_length, ← cnt_eq items hws, ← gapBytes_zero] at hfit
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h22 : (2 : UInt32).toNat = 2 := rfl
  obtain ⟨d0, e0, w0⟩ := open_put_wrote dst ENC_GSET (by omega) fuel
  have s0 : d0.size = dst.size := w0.1
  obtain ⟨n1, d1, e1, hn1, w1⟩ := enc_put_wrote d0 (by omega) 2 items.size.toUInt32.toUInt64
    (by rw [h22]; omega) fuel (by omega)
  have s1 : d1.size = dst.size := by rw [w1.1, s0]
  obtain ⟨d2, n2, i2, e2, hn2, w2⟩ := gput_loop items fuel d1 n1 0 (by simp) hws (by rw [h00]; omega)
    (by omega) (by rw [h00]; omega)
  rw [h00] at hn2 w2
  rw [h22] at hn1 w1
  have hT : [1, ENC_GSET.toUInt8] = ([1, 6] : List UInt8) := rfl
  rw [hT] at w0
  have wA := w0.trans w1 (by simp)
  have wB := wA.trans w2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  unfold gset_put
  simp only [e0, e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n2, d2, rfl, ?_, ?_⟩
  · rw [encGSet_length, ← cnt_eq items hws, ← gapBytes_zero]; omega
  · rw [encGSet, ← cnt_eq items hws, ← gapBytes_zero]; exact wB

/-- **`gset_encode`, every outcome**: `Err(.Invalid)` for an array that is
not strictly increasing, `Err(.Full)` for a destination shorter than the
canonical bytes, both with the destination as it was; otherwise the
canonical bytes are written and their length returned. -/
theorem gset_encode_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (items : Array UInt64)
    (hws : items.size < 2 ^ 32) (fuel : Nat) (hf : items.size + 12 ≤ fuel) :
    ∃ r dst', gset_encode dst items fuel = some (r, dst') ∧
      ((¬ GSetValid items.toList ∧ r = .Err .Invalid ∧ dst' = dst) ∨
       (GSetValid items.toList ∧ dst.size < (encGSet items.toList).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (GSetValid items.toList ∧ ∃ n, r = .Ok n ∧ n.toNat = (encGSet items.toList).length ∧
          Wrote dst dst' 0 (encGSet items.toList))) := by
  obtain ⟨ok, e1, hok⟩ := gset_valid_spec items hws fuel (by omega)
  unfold gset_encode
  simp only [e1, Option.bind_eq_bind, Option.bind_some]
  cases ok with
  | false =>
    refine ⟨_, _, rfl, Or.inl ⟨fun h => ?_, rfl, rfl⟩⟩
    exact absurd (hok.mpr h) (by decide)
  | true =>
    have hval := hok.mp rfl
    obtain ⟨n, e2, hn⟩ := gset_size_spec items hws fuel (by omega)
    have hd : dst.size.toUInt32.toUInt64.toNat = dst.size := by
      rw [UInt32.toNat_toUInt64, size_toUInt32 dst hs]
    simp only [e2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
    by_cases hfull : n > dst.size.toUInt32.toUInt64
    · simp only [hfull, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some]
      refine ⟨_, _, rfl, Or.inr (Or.inl ⟨hval, ?_, rfl, rfl⟩)⟩
      have : dst.size.toUInt32.toUInt64 < n := hfull
      rw [UInt64.lt_iff_toNat_lt, hd, hn] at this; exact this
    · have hfit : (encGSet items.toList).length ≤ dst.size := by
        have : ¬ dst.size.toUInt32.toUInt64 < n := hfull
        rw [UInt64.lt_iff_toNat_lt, hd, hn] at this; omega
      obtain ⟨nx, dst', e3, hnx, w⟩ := gset_put_spec dst hs items hws hfit fuel hf
      simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte, e3, Option.pure_def, Option.bind_some]
      exact ⟨_, _, rfl, Or.inr (Or.inr ⟨hval, nx, rfl, hnx, w⟩)⟩

/-! ## The G-Set: reading -/

/-- `gap_fits`: the element after `prev` at distance `gap + 1` does not
pass `2^64 - 1`. -/
def gapFits (prev gap : UInt64) : Bool := (prev != U64_MAX) && decide (gap ≤ U64_MAX - prev - 1)

theorem gap_fits_eq (prev gap : UInt64) (fuel : Nat) : gap_fits prev gap fuel = some (gapFits prev gap) := rfl

/-- A gap that fits puts the next element strictly above the last. -/
theorem gapFits_lt (prev gap : UInt64) (h : gapFits prev gap = true) : prev < prev + gap + 1 := by
  have hM : U64_MAX.toNat = 2 ^ 64 - 1 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  simp only [gapFits, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨hne, hle⟩ := h
  have hp := prev.toNat_lt
  have hne' : prev.toNat ≠ 2 ^ 64 - 1 := fun hh => hne (UInt64.toNat.inj (by rw [hh, hM]))
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, h1, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hM]; omega),
        hM]; omega),
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hM]; omega), hM, h1] at hle
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add, h1]
  omega

/-- A strictly larger element is a gap that fits. -/
theorem gapFits_of_lt (prev x : UInt64) (h : prev < x) : gapFits prev (x - prev - 1) = true := by
  have hM : U64_MAX.toNat = 2 ^ 64 - 1 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.lt_iff_toNat_lt] at h
  have hx := x.toNat_lt
  have hsub : (x - prev).toNat = x.toNat - prev.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  simp only [gapFits, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  refine ⟨fun hh => ?_, ?_⟩
  · rw [hh, hM] at h; omega
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsub, h1]; omega),
      hsub, UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, h1, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hM]; omega),
          hM]; omega),
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hM]; omega), hM, h1]
    omega

/-- What the loop of `gset_scan` checks over `n` gaps read from `at_` on:
every read succeeds and every gap after the first fits. -/
def GScan (src : Array UInt8) : Bool → UInt64 → UInt32 → Nat → Prop
  | _, _, _, 0 => True
  | first, prev, at_, n + 1 =>
    (getV src at_).next ≠ 0 ∧ (first = true ∨ gapFits prev (getV src at_).value = true) ∧
    GScan src false (if first = true then (getV src at_).value else prev + (getV src at_).value + 1)
      (getV src at_).next n

/-- **The loop of `gset_scan`.** It returns for every input, and ends
accepting at a position that is not zero exactly when `GScan` holds of the
gaps left; the position is then the one after them. -/
theorem gscan_loop (src : Array UInt8) (hs : src.size < 2 ^ 32) (head : VarintValue) (fuel : Nat) :
    ∀ (at_ : UInt32) (ok : Bool) (prev i : UInt64), at_.toNat ≤ src.size → 0 < fuel →
    (at_ ≠ 0 → src.size - at_.toNat + 13 < fuel) →
    ∃ at' ok' prev' i', gset_scan.loop1 src head at_ ok prev i fuel = some (at', ok', prev', i') ∧
      ((ok' = true ∧ at' ≠ 0) ↔
        (ok = true ∧ at_ ≠ 0 ∧ GScan src (i == 0) prev at_ (head.value.toNat - i.toNat))) ∧
      (ok' = true → at' ≠ 0 → at' = posV src at_ (head.value.toNat - i.toNat)) := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf _; omega
  | succ fuel ih =>
    intro at_ ok prev i hle _ hf
    unfold gset_scan.loop1
    by_cases hc : ((ok && (at_ != 0)) && decide (i < head.value)) = true
    · have hc' := hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc'
      obtain ⟨⟨hok, hat⟩, hlt⟩ := hc'
      have hlt' : i.toNat < head.value.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨m, hm⟩ : ∃ m, head.value.toNat - i.toNat = m + 1 := ⟨head.value.toNat - i.toNat - 1, by omega⟩
      have hi1 := toNat_succ64 i (by have := head.value.toNat_lt; omega)
      have hm' : head.value.toNat - (i + 1).toNat = m := by rw [hi1]; omega
      have hnz : ((i + 1) == (0 : UInt64)) = false := by
        apply beq_false_of_ne
        intro hz
        have := congrArg UInt64.toNat hz
        rw [hi1] at this
        exact absurd this (by show i.toNat + 1 ≠ 0; omega)
      have hfuel := hf hat
      simp only [hc, ↓reduceIte, enc_get_eq src _ fuel (by omega), gap_fits_eq, Option.bind_eq_bind,
        Option.bind_some]
      rw [hm]
      have hnle := getV_next_le src hs at_
      obtain ⟨at', ok', prev', i', heq, hiff, hpos⟩ := ih (getV src at_).next
        ((i == 0) || gapFits prev (getV src at_).value)
        (if (i == 0) = true then (getV src at_).value else prev + (getV src at_).value + 1) (i + 1) hnle
        (by omega) (fun hnz' => by
          obtain ⟨_, a1, a2⟩ := getV_canon src hs at_ hnz'
          have hp := encV_pos (getV src at_).value
          omega)
      rw [hm', hnz] at hiff
      rw [hm'] at hpos
      refine ⟨at', ok', prev', i', heq, ?_, fun h1 h2 => hpos h1 h2⟩
      rw [hiff]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨hok, hat, b, by simpa [Bool.or_eq_true] using a, c⟩
      · rintro ⟨_, _, b, a, c⟩
        exact ⟨by simpa [Bool.or_eq_true] using a, b, c⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      have hz : ok = true → at_ ≠ 0 → head.value.toNat - i.toNat = 0 := by
        intro a b
        have : ¬ i < head.value := by
          intro hlt
          apply hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨⟨a, b⟩, hlt⟩
        rw [UInt64.lt_iff_toNat_lt] at this; omega
      refine ⟨at_, ok, prev, i, rfl, ?_, fun a b => by rw [hz a b]; rfl⟩
      constructor
      · rintro ⟨a, b⟩
        rw [hz a b]
        exact ⟨a, b, trivial⟩
      · rintro ⟨a, b, _⟩; exact ⟨a, b⟩

/-- The accepted elements after `prev` increase strictly from it. -/
theorem gscan_sorted_from (src : Array UInt8) (n : Nat) : ∀ (prev : UInt64) (at_ : UInt32),
    GScan src false prev at_ n → (prev :: gsums false prev (valsAt src at_ n)).Pairwise (· < ·) := by
  induction n with
  | zero => intro _ _ _; simp [valsAt, gsums]
  | succ n ih =>
    intro prev at_ hsc
    obtain ⟨_, hfit, hrest⟩ := hsc
    have hfit' := hfit.resolve_left (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    have hlt := gapFits_lt prev _ hfit'
    have ih' := ih _ _ hrest
    simp only [valsAt, gsums, Bool.false_eq_true, ↓reduceIte]
    rw [List.pairwise_cons]
    refine ⟨fun z hz => ?_, ih'⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hlt
    · exact UInt64.lt_trans hlt ((List.pairwise_cons.mp ih').1 z hz)

/-- The accepted elements are strictly increasing. -/
theorem gscan_sorted (src : Array UInt8) (n : Nat) (at_ : UInt32) (hsc : GScan src true 0 at_ n) :
    GSetValid (gsums true 0 (valsAt src at_ n)) := by
  cases n with
  | zero => simp [valsAt, gsums, GSetValid]
  | succ n =>
    obtain ⟨_, _, hrest⟩ := hsc
    simp only [↓reduceIte] at hrest
    simp only [valsAt, gsums, ↓reduceIte]
    exact gscan_sorted_from src n _ _ hrest

/-- **Encoded gaps of a strictly increasing set pass the loop.** -/
theorem gscan_of (src : Array UInt8) (hs : src.size < 2 ^ 32) : ∀ (xs : List UInt64) (first : Bool)
    (prev : UInt64) (at_ : UInt32), at_ ≠ 0 → At src at_.toNat ((ggaps first prev xs).flatMap encV) →
    (first = false → (prev :: xs).Pairwise (· < ·)) → xs.Pairwise (· < ·) →
    GScan src first prev at_ xs.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons x xs ih =>
    intro first prev at_ hat hAt hprev hsorted
    simp only [ggaps, List.flatMap_cons] at hAt
    rw [At_append] at hAt
    obtain ⟨nx, hg, hnx⟩ := getV_at src hs at_ hat _ hAt.1
    have hp := encV_pos (if first = true then x else x - prev - 1)
    have h00 : (0 : UInt32).toNat = 0 := rfl
    have hnx' : nx ≠ 0 := fun hh => by rw [hh, h00] at hnx; omega
    show (getV src at_).next ≠ 0 ∧ (first = true ∨ gapFits prev (getV src at_).value = true) ∧
      GScan src false (if first = true then (getV src at_).value else prev + (getV src at_).value + 1)
        (getV src at_).next xs.length
    rw [hg]
    have hx : (if first = true then (if first = true then x else x - prev - 1)
        else prev + (if first = true then x else x - prev - 1) + 1) = x := by
      cases first with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, gap_back]
    simp only [hx]
    refine ⟨hnx', ?_, ih false x nx hnx' (by rw [hnx]; exact hAt.2) (fun _ => hsorted) (List.pairwise_cons.mp hsorted).2⟩
    cases first with
    | true => exact Or.inl rfl
    | false =>
      right
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact gapFits_of_lt prev x ((List.pairwise_cons.mp (hprev rfl)).1 x List.mem_cons_self)

/-- The set an encoding holds. -/
def gsetOf (src : Array UInt8) (n : Nat) : List UInt64 := gsums true 0 (valsAt src (getV src 2).next n)

theorem gsetOf_length (src : Array UInt8) (n : Nat) : (gsetOf src n).length = n := by
  rw [gsetOf, gsums_length, valsAt_length]

/-- **`gset_scan` is total, and what it accepts is canonical and valid**:
an accepted input is byte for byte the canonical encoding of the set it
holds, which is strictly increasing. -/
theorem gset_scan_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (fuel : Nat) (hf : src.size + 15 ≤ fuel) :
    gset_scan src fuel = some (.Err .Invalid) ∨
      ∃ n, gset_scan src fuel = some (.Ok n) ∧ GSetValid (gsetOf src n.toNat) ∧
        src.toList = encGSet (gsetOf src n.toNat) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨at', ok', prev', i', hl, hiff, hpos⟩ := gscan_loop src hs (getV src (openAt src ENC_GSET)) fuel
    (getV src (openAt src ENC_GSET)).next true 0 0 (getV_next_le src hs _) (by omega) (fun _ => by omega)
  rw [h0, Nat.sub_zero] at hiff hpos
  unfold gset_scan
  simp only [enc_open_eq, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some, hl,
    Option.pure_def]
  by_cases hc : ((ok' && (at' != 0)) && (at' == src.size.toUInt32)) = true
  · right
    simp only [hc, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨⟨hok, hne⟩, hend⟩ := hc
    obtain ⟨_, hnx, hsc⟩ := hiff.mp ⟨hok, hne⟩
    have hb : ((0 : UInt64) == 0) = true := rfl
    rw [hb] at hsc
    have hpv := hpos hok hne
    obtain ⟨a0, a1, a2⟩ := getV_canon src hs _ hnx
    obtain ⟨ho, hbytes⟩ := openAt_ne_zero src hs ENC_GSET (by decide) a0
    obtain ⟨v1, v2⟩ := vals_canon src hs _ _ (getV_next_le src hs _) (by rw [← hpv]; exact hne)
    have hsz := size32_end src hs _ hend
    rw [hpv] at hsz
    rw [ho] at a1 a2 v1 v2 hsz hsc ⊢
    have h22 : (2 : UInt32).toNat = 2 := rfl
    rw [h22] at a1 a2
    have hvb := vals_bytes (valsAt src (getV src 2).next (getV src 2).value.toNat)
    rw [valsAt_length] at hvb
    have hmax : (getV src 2).value.toNat < 2 ^ 32 := by omega
    have hn : (getV src 2).value.toUInt32.toNat = (getV src 2).value.toNat := by
      rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt hmax
    rw [hn]
    have hT : [1, ENC_GSET.toUInt8] = ([1, 6] : List UInt8) := rfl
    rw [hT] at hbytes
    have hcnt : UInt64.ofNat (gsetOf src (getV src 2).value.toNat).length = (getV src 2).value := by
      rw [gsetOf_length]; exact UInt64.ofNat_toNat
    have hg : ggaps true 0 (gsetOf src (getV src 2).value.toNat) =
        valsAt src (getV src 2).next (getV src 2).value.toNat := ggaps_gsums _ true 0
    refine ⟨gscan_sorted src _ _ hsc, ?_⟩
    apply toList_of_At
    · unfold encGSet
      rw [hcnt, hg, At_append, At_append]
      exact ⟨⟨hbytes, a1⟩, At_pos v1 (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)⟩
    · rw [encGSet_length, hcnt, hg]; omega
  · left
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- **`gset_scan` accepts every canonical encoding** of a strictly
increasing set, and reads back the set. -/
theorem gset_scan_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (items : Array UInt64)
    (hval : GSetValid items.toList) (hsrc : src.toList = encGSet items.toList) (fuel : Nat)
    (hf : src.size + 15 ≤ fuel) :
    gset_scan src fuel = some (.Ok items.size.toUInt32) ∧ gsetOf src items.size = items.toList := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h22 : (2 : UInt32).toNat = 2 := rfl
  have hAt := At_of_toList src _ hsrc
  have hsize : src.size = (encGSet items.toList).length := by rw [← hsrc, Array.length_toList]
  rw [encGSet_length] at hsize
  unfold encGSet at hAt
  rw [At_append, At_append] at hAt
  obtain ⟨⟨hA0, hA1⟩, hA2⟩ := hAt
  simp only [Array.length_toList] at hA1 hA2 hsize
  have hvb := vals_bytes (ggaps true 0 items.toList)
  rw [ggaps_length, Array.length_toList] at hvb
  have hws : items.size < 2 ^ 32 := by omega
  have hT : ([1, 6] : List UInt8) = [1, ENC_GSET.toUInt8] := rfl
  have ho := openAt_at src hs ENC_GSET (by decide) (hT ▸ hA0)
  have p1 := encV_pos (UInt64.ofNat items.size)
  obtain ⟨n1, g1, hn1⟩ := getV_at src hs 2 (by decide) (UInt64.ofNat items.size) (At_pos hA1 (by simp [h22]))
  have hn1' : n1 ≠ 0 := fun hh => by rw [hh, h00] at hn1; omega
  have hvn : (UInt64.ofNat items.size).toNat = items.size := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hA2' : At src n1.toNat ((ggaps true 0 items.toList).flatMap encV) := At_pos hA2 (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨v1, v2⟩ := vals_at src hs (ggaps true 0 items.toList) n1 hn1' hA2'
  rw [ggaps_length, Array.length_toList] at v1 v2
  have hsc : GScan src true 0 n1 items.size := by
    have := gscan_of src hs items.toList true 0 n1 hn1' hA2' (fun hh => by cases hh) hval
    rwa [Array.length_toList] at this
  obtain ⟨at', ok', prev', i', hl, hiff, hpos⟩ := gscan_loop src hs (getV src (openAt src ENC_GSET)) fuel
    (getV src (openAt src ENC_GSET)).next true 0 0 (getV_next_le src hs _) (by omega) (fun _ => by omega)
  rw [h0, Nat.sub_zero, ho, g1] at hiff hpos
  rw [ho, g1] at hl
  simp only [hvn] at hiff hpos
  have hb : ((0 : UInt64) == 0) = true := rfl
  rw [hb] at hiff
  obtain ⟨hok, hne⟩ := hiff.mpr ⟨trivial, hn1', hsc⟩
  have hend : at' = src.size.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hpos hok hne, v2, size_toUInt32 src hs]; omega
  have h32 : (UInt64.ofNat items.size).toUInt32 = items.size.toUInt32 := by
    apply UInt32.toNat.inj
    rw [UInt64.toNat_toUInt32, hvn, ofNat32_toNat _ hws]; exact Nat.mod_eq_of_lt hws
  refine ⟨?_, by rw [gsetOf, g1, v1, gsums_ggaps]⟩
  unfold gset_scan
  simp only [enc_open_eq, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some, ho, g1, hl,
    Option.pure_def, h32]
  rw [if_pos (by rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hok, hne⟩, hend⟩)]

theorem gfill_loop (src : Array UInt8) (count : UInt32) (fuel : Nat) :
    ∀ (items : Array UInt64) (at_ : UInt32) (prev : UInt64) (i : UInt32), i.toNat ≤ count.toNat →
    (count.toNat - i.toNat) + 11 < fuel →
    ∃ items' at' prev' i', gset_fill.loop1 items src count at_ prev i fuel = some (items', at', prev', i') ∧
      items'.size = items.size ∧
      ∀ k, items'.getD k 0 = if i.toNat ≤ k ∧ k < count.toNat ∧ k < items.size
        then (gsums (i == 0) prev (valsAt src at_ (count.toNat - i.toNat))).getD (k - i.toNat) 0
        else items.getD k 0 := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro items at_ prev i hi hf
    unfold gset_fill.loop1
    by_cases hc : i < count
    · have hlt : i.toNat < count.toNat := UInt32.lt_iff_toNat_lt.mp hc
      have hi1 := toNat_succ i (by have := count.toNat_lt; omega)
      obtain ⟨m, hm⟩ : ∃ m, count.toNat - i.toNat = m + 1 := ⟨count.toNat - i.toNat - 1, by omega⟩
      have hm' : count.toNat - (i + 1).toNat = m := by rw [hi1]; omega
      have hnz : ((i + 1) == (0 : UInt32)) = false := by
        apply beq_false_of_ne
        intro hz
        have := congrArg UInt32.toNat hz
        rw [hi1] at this
        exact absurd this (by show i.toNat + 1 ≠ 0; omega)
      simp only [hc, decide_true, ↓reduceIte, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind,
        Option.bind_some]
      obtain ⟨items', at', prev', i', heq, hsz, hread⟩ := ih
        (items.setIfInBounds i.toNat (if (i == 0) = true then (getV src at_).value
          else prev + (getV src at_).value + 1)) (getV src at_).next
        (if (i == 0) = true then (getV src at_).value else prev + (getV src at_).value + 1) (i + 1)
        (by omega) (by omega)
      refine ⟨items', at', prev', i', heq, by rw [hsz, Array.size_setIfInBounds], fun k => ?_⟩
      rw [hread k, getD_set, Array.size_setIfInBounds, hm', hnz, hi1, hm]
      simp only [valsAt, gsums]
      by_cases hk : i.toNat + 1 ≤ k ∧ k < count.toNat ∧ k < items.size
      · rw [if_pos hk, if_pos (show i.toNat ≤ k ∧ k < count.toNat ∧ k < items.size by omega),
          show k - i.toNat = (k - (i.toNat + 1)) + 1 by omega, List.getD_cons_succ]
      · rw [if_neg hk]
        by_cases hki : i.toNat = k ∧ i.toNat < items.size
        · rw [if_pos hki, if_pos (show i.toNat ≤ k ∧ k < count.toNat ∧ k < items.size by omega), ← hki.1,
            Nat.sub_self, List.getD_cons_zero]
        · rw [if_neg hki, if_neg (show ¬ (i.toNat ≤ k ∧ k < count.toNat ∧ k < items.size) by omega)]
    · have hge : ¬ i.toNat < count.toNat := fun hh => hc (UInt32.lt_iff_toNat_lt.mpr hh)
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨items, at_, prev, i, rfl, rfl, fun k => by rw [if_neg (by omega)]⟩

/-- **What `gset_fill` stores**: the set the encoding holds at
`items[0:count]`, the storage after it as it was. -/
theorem gset_fill_spec (src : Array UInt8) (items : Array UInt64) (count : UInt32)
    (hfit : count.toNat ≤ items.size) (fuel : Nat) (hf : count.toNat + 12 ≤ fuel) :
    ∃ items', gset_fill items src count fuel = some ((), items') ∧
      items'.toList = gsetOf src count.toNat ++ items.toList.drop count.toNat := by
  have h00 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨items', at', prev', i', heq, hsz, hread⟩ := gfill_loop src count fuel items (getV src 2).next 0 0
    (by simp) (by rw [h00]; omega)
  have heq' : gset_fill.loop1 items src count (getV src ENC_HEAD).next 0 0 fuel =
      some (items', at', prev', i') := heq
  unfold gset_fill
  simp only [enc_get_eq src _ fuel (by omega), heq', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨items', rfl, ?_⟩
  have hl := gsetOf_length src count.toNat
  have hb : ((0 : UInt32) == 0) = true := rfl
  have := prefix_toList items items' 0 (gsetOf src count.toNat)
    (fun k => (gsetOf src count.toNat).getD k 0) hsz (by omega)
    (fun k hk => list_getD_some _ _ k hk) (fun k => by
      rw [hread k, h00, hl, hb]
      by_cases hk : k < count.toNat
      · rw [if_pos (by omega), if_pos hk]; rfl
      · rw [if_neg (by omega), if_neg hk])
  rw [this, hl]

/-- **`gset_decode`, every outcome**, given what the scan returned: its
error with the storage as it was; `Err(.Full)` with the storage as it was
when the set does not fit; otherwise the count, the set at
`items[0:count]` and the storage after it as it was. -/
theorem gset_decode_spec (items : Array UInt64) (src : Array UInt8) (hit : items.size < 2 ^ 32)
    (fuel : Nat) (hf : items.size + 12 ≤ fuel) (r0 : Result_u32_Error)
    (hscan : gset_scan src fuel = some r0) :
    (∀ e, r0 = .Err e → gset_decode items src fuel = some (.Err e, items)) ∧
    (∀ n, r0 = .Ok n → items.size < n.toNat → gset_decode items src fuel = some (.Err .Full, items)) ∧
    (∀ n, r0 = .Ok n → n.toNat ≤ items.size → ∃ items',
      gset_decode items src fuel = some (.Ok n, items') ∧
      items'.toList = gsetOf src n.toNat ++ items.toList.drop n.toNat) := by
  unfold gset_decode
  simp only [hscan, Option.bind_eq_bind, Option.bind_some]
  refine ⟨fun e he => by subst he; rfl, fun n hn hlt => ?_, fun n hn hle => ?_⟩
  · subst hn
    have hb : decide (n > items.size.toUInt32) = true := by
      apply decide_eq_true
      show items.size.toUInt32 < n
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hit]; exact hlt
    simp only [hb, ↓reduceIte, Option.pure_def, Option.bind_some]
  · subst hn
    have hb : decide (n > items.size.toUInt32) = false := by
      apply decide_eq_false
      show ¬ items.size.toUInt32 < n
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32 items hit]; omega
    obtain ⟨items', e1, h1⟩ := gset_fill_spec src items n hle fuel (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, e1, Option.pure_def, Option.bind_some]
    exact ⟨items', rfl, h1⟩

/-- **The G-Set round trip through the extracted functions.** For a
strictly increasing array and a destination that holds its encoding,
`gset_encode` returns the length `n`, and `gset_decode` of exactly the `n`
bytes written, into storage that holds the set, returns the count and
stores the set at the front. -/
theorem gset_encode_decode (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (items : Array UInt64)
    (hws : items.size < 2 ^ 32) (hval : GSetValid items.toList)
    (hfit : (encGSet items.toList).length ≤ dst.size) (items2 : Array UInt64) (h2 : items2.size < 2 ^ 32)
    (hcap : items.size ≤ items2.size) (fuel : Nat) (hf : dst.size + items2.size + 15 ≤ fuel) :
    ∃ n dst' items', gset_encode dst items fuel = some (.Ok n, dst') ∧
      n.toNat = (encGSet items.toList).length ∧
      gset_decode items2 (dst'.extract 0 n.toNat) fuel = some (.Ok items.size.toUInt32, items') ∧
      items'.toList = items.toList ++ items2.toList.drop items.size := by
  obtain ⟨r, dst', heq, hcases⟩ := gset_encode_spec dst hs items hws fuel (by omega)
  rcases hcases with ⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨_, n, hr, hn, hw⟩
  · exact absurd hval hbad
  · omega
  · have hsrc := extract_of_wrote dst dst' _ hw
    rw [← hn] at hsrc
    have hsz : (dst'.extract 0 n.toNat).size ≤ dst.size := by rw [Array.size_extract, hw.1]; omega
    obtain ⟨hscan, hset⟩ := gset_scan_encoded (dst'.extract 0 n.toNat) (by omega) items hval hsrc fuel
      (by omega)
    obtain ⟨_, _, hok⟩ := gset_decode_spec items2 (dst'.extract 0 n.toNat) h2 fuel (by omega) _ hscan
    have h32 := ofNat32_toNat items.size hws
    obtain ⟨items', hdec, hlist⟩ := hok _ rfl (by rw [h32]; exact hcap)
    rw [h32, hset] at hlist
    exact ⟨n, dst', items', by rw [heq, hr], hn, hdec, hlist⟩

end Oak.Stdlib.Crdt.CodecRefinement
