import Oak.Stdlib.CrdtCodecSetRefinement

/-!
# Oak.Stdlib.CrdtCodecLwwSetRefinement — the LWW-Element-Set codec

Continues `CrdtCodecSetRefinement.lean` over the extracted `lwwset_size`,
`lwwset_put`, `lwwset_encode`, `lwwset_scan`, `lwwset_fill` and
`lwwset_decode` of `stdlib/crdt_codec.oak`, for every input of `u32`
length. The loops have the shape of the G-Set's with three integers per
element: the key as its gap from the key before it, then both timestamps
whole.

* `encLwwSet`: the byte model — the header, the count, then per element the
  key gap, `add` and `rm` (`lflat`).
* `lwwset_size_spec`, `lwwset_put_spec`, `lwwset_encode_spec`: every
  outcome of `lwwset_encode` — `Err(.Invalid)` for an array `lwwset_valid`
  refuses, `Err(.Full)` for a short destination, both with the destination
  as it was, otherwise the canonical bytes from position 0 and nothing
  after them.
* `lscan_loop`, `LScan`: the loop of `lwwset_scan` returns for every input
  and accepts exactly when every read succeeds, every key gap after the
  first fits, and no element has both timestamps zero.
* `lwwset_scan_spec`: **the scan is total, and what it accepts is byte for
  byte the canonical encoding of the set it holds, which `lwwset_valid`
  accepts.** `lwwset_scan_encoded`: it accepts every canonical encoding of
  a valid set.
* `lwwset_fill_spec`, `lwwset_decode_spec`: every outcome of
  `lwwset_decode`.
* `lwwset_encode_decode`: `decode(encode(s)) = s` through the extracted
  functions.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.CodecRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.SyncRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## The LWW-Element-Set: the bytes -/

/-- A record list as the codec writes it: per element the key (the first)
or its difference from the key before it, minus one; then `add`; then
`rm`. -/
def lflat : Bool → UInt64 → List LwwElem → List UInt64
  | _, _, [] => []
  | first, prev, x :: xs =>
    (if first then x.key else x.key - prev - 1) :: x.add :: x.rm :: lflat false x.key xs

theorem lflat_length (xs : List LwwElem) : ∀ f p, (lflat f p xs).length = 3 * xs.length := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro f p; simp [lflat, ih]; omega

/-- **The canonical bytes of an LWW-Element-Set**: the header, the count,
the records. -/
def encLwwSet (items : List LwwElem) : List UInt8 :=
  [1, 7] ++ encV (UInt64.ofNat items.length) ++ (lflat true 0 items).flatMap encV

theorem encLwwSet_length (items : List LwwElem) : (encLwwSet items).length =
    2 + (encV (UInt64.ofNat items.length)).length + ((lflat true 0 items).flatMap encV).length := by
  simp [encLwwSet]; omega

/-- The key gap the codec writes at position `i`. -/
def gapK (items : Array LwwElem) (i : Nat) : UInt64 :=
  if i = 0 then (items.getD 0 default).key
  else (items.getD i default).key - (items.getD (i - 1) default).key - 1

/-- The bytes of the records from position `i` on. -/
def recBytes (items : Array LwwElem) (i : Nat) : List UInt8 :=
  (lflat (decide (i = 0)) (items.getD (i - 1) default).key (items.toList.drop i)).flatMap encV

/-- The bytes of the record at position `i`. -/
def recAtBytes (items : Array LwwElem) (i : Nat) : List UInt8 :=
  encV (gapK items i) ++ (encV (items.getD i default).add ++ encV (items.getD i default).rm)

theorem recAtBytes_length (items : Array LwwElem) (i : Nat) : (recAtBytes items i).length =
    (encV (gapK items i)).length + (encV (items.getD i default).add).length +
      (encV (items.getD i default).rm).length := by
  simp [recAtBytes]; omega

theorem recBytes_end (items : Array LwwElem) (i : Nat) (h : items.size ≤ i) : recBytes items i = [] := by
  unfold recBytes
  rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem recBytes_step (items : Array LwwElem) (i : Nat) (h : i < items.size) :
    recBytes items i = recAtBytes items i ++ recBytes items (i + 1) := by
  unfold recBytes recAtBytes gapK
  rw [drop_cons_getD items i default h]
  by_cases hz : i = 0
  · subst hz; simp [lflat]
  · simp [lflat, hz]

theorem recBytes_zero (items : Array LwwElem) :
    recBytes items 0 = (lflat true 0 items.toList).flatMap encV := by
  simp [recBytes]
  cases items.toList with
  | nil => rfl
  | cons x xs => simp [lflat]

theorem gapk_val (items : Array LwwElem) (i : UInt32) :
    (if (i == 0) = true then (items.getD i.toNat default).key
      else (items.getD i.toNat default).key - (items.getD (i - 1).toNat default).key - 1) =
      gapK items i.toNat := by
  have h0 : (0 : UInt32).toNat = 0 := rfl
  by_cases hz : i = 0
  · subst hz; simp [gapK, h0]
  · have hpos : 1 ≤ i.toNat := by
      apply Nat.pos_of_ne_zero
      intro h; exact hz (UInt32.toNat.inj h)
    have hb : (i == 0) = false := beq_false_of_ne hz
    simp only [hb, Bool.false_eq_true, ↓reduceIte, gapK, toNat_pred i hpos]
    rw [if_neg (by omega)]

theorem lsize_loop (items : Array LwwElem) (fuel : Nat) :
    ∀ (size : UInt64) (i : UInt32), i.toNat ≤ items.size → items.size < 2 ^ 32 →
    size.toNat + 30 * (items.size - i.toNat) < 2 ^ 64 → (items.size - i.toNat) + 10 < fuel →
    ∃ size' i', lwwset_size.loop1 items size i fuel = some (size', i') ∧
      size'.toNat = size.toNat + (recBytes items i.toNat).length := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro size i hi hws hsz hf
    unfold lwwset_size.loop1
    by_cases hc : i.toNat < items.size
    · have hcd : decide (i < items.size.toUInt32) = true := decide_eq_true ((lt_size_iff items hws i).mpr hc)
      obtain ⟨r1, e1, h1⟩ := enc_size_spec (gapK items i.toNat) fuel (by omega)
      obtain ⟨r2, e2, h2⟩ := enc_size_spec (items.getD i.toNat default).add fuel (by omega)
      obtain ⟨r3, e3, h3⟩ := enc_size_spec (items.getD i.toNat default).rm fuel (by omega)
      rw [← encV_length] at h1 h2 h3
      have l1 := encV_le (gapK items i.toNat)
      have l2 := encV_le (items.getD i.toNat default).add
      have l3 := encV_le (items.getD i.toNat default).rm
      have hi1 := toNat_succ i (by omega)
      have hnew : (size + r1 + r2 + r3).toNat = size.toNat + (recAtBytes items i.toNat).length := by
        rw [recAtBytes_length]
        simp only [UInt64.toNat_add]; omega
      obtain ⟨size', i', e4, h4⟩ := ih (size + r1 + r2 + r3) (i + 1) (by omega) hws
        (by rw [hnew, recAtBytes_length]; omega) (by omega)
      simp only [hcd, ↓reduceIte, gapk_val, e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some]
      refine ⟨size', i', rfl, ?_⟩
      rw [h4, hnew, hi1, recBytes_step items i.toNat hc, List.length_append]; omega
    · have hcd : decide (i < items.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff items hws i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨size, i, rfl, ?_⟩
      rw [recBytes_end items i.toNat (by omega)]; rfl

/-- **`lwwset_size` is the length of the canonical bytes.** -/
theorem lwwset_size_spec (items : Array LwwElem) (hws : items.size < 2 ^ 32) (fuel : Nat)
    (hf : items.size + 11 ≤ fuel) :
    ∃ n, lwwset_size items fuel = some n ∧ n.toNat = (encLwwSet items.toList).length := by
  obtain ⟨r1, e1, h1⟩ := enc_size_spec items.size.toUInt32.toUInt64 fuel (by omega)
  rw [← encV_length] at h1
  have t1 := encV_le items.size.toUInt32.toUInt64
  have h2' : ENC_HEAD.toUInt64.toNat = 2 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have hS : (ENC_HEAD.toUInt64 + r1).toNat = 2 + (encV items.size.toUInt32.toUInt64).length := by
    rw [UInt64.toNat_add, h2']; omega
  obtain ⟨n, i', e2, h2⟩ := lsize_loop items fuel _ 0 (by simp) hws (by rw [hS, h00]; omega)
    (by rw [h00]; omega)
  unfold lwwset_size
  simp only [e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n, rfl, ?_⟩
  rw [h2, hS, h00, recBytes_zero, encLwwSet_length, ← cnt_eq items hws]

theorem lput_loop (items : Array LwwElem) (fuel : Nat) :
    ∀ (dst : Array UInt8) (at_ i : UInt32), i.toNat ≤ items.size → items.size < 2 ^ 32 →
    at_.toNat + (recBytes items i.toNat).length ≤ dst.size → dst.size < 2 ^ 32 →
    (items.size - i.toNat) + 10 < fuel →
    ∃ dst' at' i', lwwset_put.loop1 dst items at_ i fuel = some (dst', at', i') ∧
      at'.toNat = at_.toNat + (recBytes items i.toNat).length ∧
      Wrote dst dst' at_.toNat (recBytes items i.toNat) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst at_ i hi hws hfit hs hf
    unfold lwwset_put.loop1
    by_cases hc : i.toNat < items.size
    · have hcd : decide (i < items.size.toUInt32) = true := decide_eq_true ((lt_size_iff items hws i).mpr hc)
      have hi1 := toNat_succ i (by omega)
      rw [recBytes_step items i.toNat hc, List.length_append, recAtBytes_length] at hfit
      rw [recBytes_step items i.toNat hc, List.length_append, recAtBytes_length]
      obtain ⟨n1, d1, e1, hn1, w1⟩ := enc_put_wrote dst hs at_ (gapK items i.toNat) (by omega) fuel (by omega)
      obtain ⟨n2, d2, e2, hn2, w2⟩ := enc_put_wrote d1 (by rw [w1.1]; exact hs) n1
        (items.getD i.toNat default).add (by rw [w1.1]; omega) fuel (by omega)
      obtain ⟨n3, d3, e3, hn3, w3⟩ := enc_put_wrote d2 (by rw [w2.1, w1.1]; exact hs) n2
        (items.getD i.toNat default).rm (by rw [w2.1, w1.1]; omega) fuel (by omega)
      obtain ⟨dst', at', i', e4, hat', w4⟩ := ih d3 n3 (i + 1) (by omega) hws
        (by rw [w3.1, w2.1, w1.1, hi1]; omega) (by rw [w3.1, w2.1, w1.1]; exact hs) (by omega)
      rw [hi1] at hat' w4
      simp only [hcd, ↓reduceIte, gapk_val, e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some]
      refine ⟨dst', at', i', rfl, by omega, ?_⟩
      have w23 := w2.trans w3 hn2
      have w123 := w1.trans w23 hn1
      exact w123.trans w4 (by rw [List.length_append, List.length_append]; omega)
    · have hcd : decide (i < items.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff items hws i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      rw [recBytes_end items i.toNat (by omega)] at hfit ⊢
      exact ⟨dst, at_, i, rfl, rfl, Wrote.refl dst _ (by simpa using hfit)⟩

/-- **What `lwwset_put` writes**: where they fit, exactly the canonical
bytes from position 0, and nothing after them. -/
theorem lwwset_put_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (items : Array LwwElem)
    (hws : items.size < 2 ^ 32) (hfit : (encLwwSet items.toList).length ≤ dst.size) (fuel : Nat)
    (hf : items.size + 12 ≤ fuel) :
    ∃ nx dst', lwwset_put dst items fuel = some (nx, dst') ∧ nx.toNat = (encLwwSet items.toList).length ∧
      Wrote dst dst' 0 (encLwwSet items.toList) := by
  rw [encLwwSet_length, ← cnt_eq items hws, ← recBytes_zero] at hfit
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h22 : (2 : UInt32).toNat = 2 := rfl
  obtain ⟨d0, e0, w0⟩ := open_put_wrote dst ENC_LWWSET (by omega) fuel
  have s0 : d0.size = dst.size := w0.1
  obtain ⟨n1, d1, e1, hn1, w1⟩ := enc_put_wrote d0 (by omega) 2 items.size.toUInt32.toUInt64
    (by rw [h22]; omega) fuel (by omega)
  have s1 : d1.size = dst.size := by rw [w1.1, s0]
  obtain ⟨d2, n2, i2, e2, hn2, w2⟩ := lput_loop items fuel d1 n1 0 (by simp) hws (by rw [h00]; omega)
    (by omega) (by rw [h00]; omega)
  rw [h00] at hn2 w2
  rw [h22] at hn1 w1
  have hT : [1, ENC_LWWSET.toUInt8] = ([1, 7] : List UInt8) := rfl
  rw [hT] at w0
  have wA := w0.trans w1 (by simp)
  have wB := wA.trans w2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  unfold lwwset_put
  simp only [e0, e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n2, d2, rfl, ?_, ?_⟩
  · rw [encLwwSet_length, ← cnt_eq items hws, ← recBytes_zero]; omega
  · rw [encLwwSet, ← cnt_eq items hws, ← recBytes_zero]; exact wB

/-- **`lwwset_encode`, every outcome**: `Err(.Invalid)` for an array
`lwwset_valid` refuses, `Err(.Full)` for a destination shorter than the
canonical bytes, both with the destination as it was; otherwise the
canonical bytes are written and their length returned. -/
theorem lwwset_encode_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (items : Array LwwElem)
    (hws : items.size < 2 ^ 32) (fuel : Nat) (hf : items.size + 12 ≤ fuel) :
    ∃ r dst', lwwset_encode dst items fuel = some (r, dst') ∧
      ((¬ LwwValid items.toList ∧ r = .Err .Invalid ∧ dst' = dst) ∨
       (LwwValid items.toList ∧ dst.size < (encLwwSet items.toList).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (LwwValid items.toList ∧ ∃ n, r = .Ok n ∧ n.toNat = (encLwwSet items.toList).length ∧
          Wrote dst dst' 0 (encLwwSet items.toList))) := by
  obtain ⟨ok, e1, hok⟩ := lwwset_valid_spec items hws fuel (by omega)
  unfold lwwset_encode
  simp only [e1, Option.bind_eq_bind, Option.bind_some]
  cases ok with
  | false =>
    refine ⟨_, _, rfl, Or.inl ⟨fun h => ?_, rfl, rfl⟩⟩
    exact absurd (hok.mpr h) (by decide)
  | true =>
    have hval := hok.mp rfl
    obtain ⟨n, e2, hn⟩ := lwwset_size_spec items hws fuel (by omega)
    have hd : dst.size.toUInt32.toUInt64.toNat = dst.size := by
      rw [UInt32.toNat_toUInt64, size_toUInt32 dst hs]
    simp only [e2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
    by_cases hfull : n > dst.size.toUInt32.toUInt64
    · simp only [hfull, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some]
      refine ⟨_, _, rfl, Or.inr (Or.inl ⟨hval, ?_, rfl, rfl⟩)⟩
      have : dst.size.toUInt32.toUInt64 < n := hfull
      rw [UInt64.lt_iff_toNat_lt, hd, hn] at this; exact this
    · have hfit : (encLwwSet items.toList).length ≤ dst.size := by
        have : ¬ dst.size.toUInt32.toUInt64 < n := hfull
        rw [UInt64.lt_iff_toNat_lt, hd, hn] at this; omega
      obtain ⟨nx, dst', e3, hnx, w⟩ := lwwset_put_spec dst hs items hws hfit fuel hf
      simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte, e3, Option.pure_def, Option.bind_some]
      exact ⟨_, _, rfl, Or.inr (Or.inr ⟨hval, nx, rfl, hnx, w⟩)⟩

/-! ## The LWW-Element-Set: reading -/

/-- The `n` records read from `at_` on. -/
def lwwAt (src : Array UInt8) : Bool → UInt64 → UInt32 → Nat → List LwwElem
  | _, _, _, 0 => []
  | first, prev, at_, n + 1 =>
    ⟨if first = true then (getV src at_).value else prev + (getV src at_).value + 1,
      (getV src (getV src at_).next).value,
      (getV src (getV src (getV src at_).next).next).value⟩ ::
    lwwAt src false (if first = true then (getV src at_).value else prev + (getV src at_).value + 1)
      (getV src (getV src (getV src at_).next).next).next n

theorem lwwAt_length (src : Array UInt8) (n : Nat) : ∀ f p at_, (lwwAt src f p at_ n).length = n := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih => intro f p at_; simp [lwwAt, ih]

theorem valsAt_three (src : Array UInt8) (at_ : UInt32) (n : Nat) :
    valsAt src at_ (3 * (n + 1)) = (getV src at_).value :: (getV src (getV src at_).next).value ::
      (getV src (getV src (getV src at_).next).next).value ::
      valsAt src (getV src (getV src (getV src at_).next).next).next (3 * n) := rfl

theorem posV_three (src : Array UInt8) (at_ : UInt32) (n : Nat) :
    posV src at_ (3 * (n + 1)) = posV src (getV src (getV src (getV src at_).next).next).next (3 * n) := rfl

/-- The integers of the records read are the integers read. -/
theorem lflat_lwwAt (src : Array UInt8) (n : Nat) : ∀ (f : Bool) (p : UInt64) (at_ : UInt32),
    lflat f p (lwwAt src f p at_ n) = valsAt src at_ (3 * n) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro f p at_
    rw [valsAt_three]
    cases f with
    | true => simp only [lwwAt, lflat, ↓reduceIte, ih]
    | false => simp only [lwwAt, lflat, Bool.false_eq_true, ↓reduceIte, gap_forth, ih]

/-- What the loop of `lwwset_scan` checks over `n` records read from `at_`
on: every read succeeds, every key gap after the first fits, and no record
has both timestamps zero. -/
def LScan (src : Array UInt8) : Bool → UInt64 → UInt32 → Nat → Prop
  | _, _, _, 0 => True
  | first, prev, at_, n + 1 =>
    (getV src (getV src (getV src at_).next).next).next ≠ 0 ∧
    (first = true ∨ gapFits prev (getV src at_).value = true) ∧
    ((getV src (getV src at_).next).value ≠ 0 ∨ (getV src (getV src (getV src at_).next).next).value ≠ 0) ∧
    LScan src false (if first = true then (getV src at_).value else prev + (getV src at_).value + 1)
      (getV src (getV src (getV src at_).next).next).next n

/-- **The loop of `lwwset_scan`.** It returns for every input, and ends
accepting at a position that is not zero exactly when `LScan` holds of the
records left; the position is then the one after them. -/
theorem lscan_loop (src : Array UInt8) (hs : src.size < 2 ^ 32) (head : VarintValue) (fuel : Nat) :
    ∀ (at_ : UInt32) (ok : Bool) (prev i : UInt64), at_.toNat ≤ src.size → 0 < fuel →
    (at_ ≠ 0 → src.size - at_.toNat + 13 < fuel) →
    ∃ at' ok' prev' i', lwwset_scan.loop1 src head at_ ok prev i fuel = some (at', ok', prev', i') ∧
      ((ok' = true ∧ at' ≠ 0) ↔
        (ok = true ∧ at_ ≠ 0 ∧ LScan src (i == 0) prev at_ (head.value.toNat - i.toNat))) ∧
      (ok' = true → at' ≠ 0 → at' = posV src at_ (3 * (head.value.toNat - i.toNat))) := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf _; omega
  | succ fuel ih =>
    intro at_ ok prev i hle _ hf
    unfold lwwset_scan.loop1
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
      rw [hm, posV_three]
      obtain ⟨at', ok', prev', i', heq, hiff, hpos⟩ := ih (getV src (getV src (getV src at_).next).next).next
        (((i == 0) || gapFits prev (getV src at_).value) &&
          (((getV src (getV src at_).next).value != 0) ||
            ((getV src (getV src (getV src at_).next).next).value != 0)))
        (if (i == 0) = true then (getV src at_).value else prev + (getV src at_).value + 1) (i + 1)
        (getV_next_le src hs _) (by omega) (fun hnz' => by
          obtain ⟨c0, _, c2⟩ := getV_canon src hs _ hnz'
          obtain ⟨b0, _, b2⟩ := getV_canon src hs _ c0
          obtain ⟨_, _, a2⟩ := getV_canon src hs _ b0
          have p1 := encV_pos (getV src at_).value
          have p2 := encV_pos (getV src (getV src at_).next).value
          have p3 := encV_pos (getV src (getV src (getV src at_).next).next).value
          have hle3 := getV_next_le src hs (getV src (getV src at_).next).next
          omega)
      rw [hm', hnz] at hiff
      rw [hm'] at hpos
      refine ⟨at', ok', prev', i', heq, ?_, fun h1 h2 => hpos h1 h2⟩
      rw [hiff]
      constructor
      · rintro ⟨a, b, c⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at a
        exact ⟨hok, hat, b, by simpa using a.1, a.2, c⟩
      · rintro ⟨_, _, b, a, a', c⟩
        refine ⟨?_, b, c⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
        exact ⟨by simpa using a, a'⟩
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

/-- The accepted records after `prev` have keys that increase strictly
from it. -/
theorem lscan_sorted_from (src : Array UInt8) (n : Nat) : ∀ (prev : UInt64) (at_ : UInt32),
    LScan src false prev at_ n →
    (lwwAt src false prev at_ n).Pairwise (fun x y => x.key < y.key) ∧
      ∀ e, e ∈ lwwAt src false prev at_ n → prev < e.key := by
  induction n with
  | zero => intro _ _ _; simp [lwwAt]
  | succ n ih =>
    intro prev at_ hsc
    obtain ⟨_, hfit, _, hrest⟩ := hsc
    have hfit' := hfit.resolve_left (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    have hlt := gapFits_lt prev _ hfit'
    obtain ⟨ih1, ih2⟩ := ih _ _ hrest
    simp only [lwwAt, Bool.false_eq_true, ↓reduceIte]
    refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ih2 z hz, ih1⟩, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hlt
    · exact UInt64.lt_trans hlt (ih2 e he)

theorem lscan_live (src : Array UInt8) (n : Nat) : ∀ (first : Bool) (prev : UInt64) (at_ : UInt32),
    LScan src first prev at_ n → ∀ e, e ∈ lwwAt src first prev at_ n → e.add ≠ 0 ∨ e.rm ≠ 0 := by
  induction n with
  | zero => intro _ _ _ _ e he; simp [lwwAt] at he
  | succ n ih =>
    intro first prev at_ hsc e he
    obtain ⟨_, _, hlive, hrest⟩ := hsc
    rcases List.mem_cons.mp he with rfl | he
    · exact hlive
    · exact ih _ _ _ hrest e he

/-- The accepted records are a valid set. -/
theorem lscan_valid (src : Array UInt8) (n : Nat) (at_ : UInt32) (hsc : LScan src true 0 at_ n) :
    LwwValid (lwwAt src true 0 at_ n) := by
  refine ⟨?_, lscan_live src n true 0 at_ hsc⟩
  cases n with
  | zero => simp [lwwAt]
  | succ n =>
    obtain ⟨_, _, _, hrest⟩ := hsc
    simp only [↓reduceIte] at hrest
    obtain ⟨h1, h2⟩ := lscan_sorted_from src n _ _ hrest
    simp only [lwwAt, ↓reduceIte]
    exact List.pairwise_cons.mpr ⟨fun z hz => h2 z hz, h1⟩

/-- **Encoded records of a valid set pass the loop**, and read back. -/
theorem lscan_of (src : Array UInt8) (hs : src.size < 2 ^ 32) : ∀ (xs : List LwwElem) (first : Bool)
    (prev : UInt64) (at_ : UInt32), at_ ≠ 0 → At src at_.toNat ((lflat first prev xs).flatMap encV) →
    (first = false → ∀ x, x ∈ xs → prev < x.key) → xs.Pairwise (fun x y => x.key < y.key) →
    (∀ e, e ∈ xs → e.add ≠ 0 ∨ e.rm ≠ 0) →
    LScan src first prev at_ xs.length ∧ lwwAt src first prev at_ xs.length = xs := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ _; exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    intro first prev at_ hat hAt hprev hsorted hlive
    simp only [lflat, List.flatMap_cons] at hAt
    rw [At_append, At_append, At_append] at hAt
    obtain ⟨hA1, hA2, hA3, hA4⟩ := hAt
    have h00 : (0 : UInt32).toNat = 0 := rfl
    obtain ⟨n1, g1, hn1⟩ := getV_at src hs at_ hat _ hA1
    have p1 := encV_pos (if first = true then x.key else x.key - prev - 1)
    have hn1' : n1 ≠ 0 := fun hh => by rw [hh, h00] at hn1; omega
    obtain ⟨n2, g2, hn2⟩ := getV_at src hs n1 hn1' _ (by rw [hn1]; exact hA2)
    have p2 := encV_pos x.add
    have hn2' : n2 ≠ 0 := fun hh => by rw [hh, h00] at hn2; omega
    obtain ⟨n3, g3, hn3⟩ := getV_at src hs n2 hn2' _ (by rw [hn2, hn1]; exact hA3)
    have p3 := encV_pos x.rm
    have hn3' : n3 ≠ 0 := fun hh => by rw [hh, h00] at hn3; omega
    have hx : (if first = true then (if first = true then x.key else x.key - prev - 1)
        else prev + (if first = true then x.key else x.key - prev - 1) + 1) = x.key := by
      cases first with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, gap_back]
    have hs' := List.pairwise_cons.mp hsorted
    obtain ⟨i1, i2⟩ := ih false x.key n3 hn3' (by
        rw [hn3, hn2, hn1]
        exact At_pos hA4 (by omega)) (fun _ z hz => hs'.1 z hz) hs'.2
      (fun e he => hlive e (List.mem_cons_of_mem x he))
    constructor
    · show (getV src (getV src (getV src at_).next).next).next ≠ 0 ∧
        (first = true ∨ gapFits prev (getV src at_).value = true) ∧
        ((getV src (getV src at_).next).value ≠ 0 ∨
          (getV src (getV src (getV src at_).next).next).value ≠ 0) ∧
        LScan src false (if first = true then (getV src at_).value else prev + (getV src at_).value + 1)
          (getV src (getV src (getV src at_).next).next).next xs.length
      rw [g1]
      simp only [g2, g3, hx]
      refine ⟨hn3', ?_, hlive x List.mem_cons_self, i1⟩
      cases first with
      | true => exact Or.inl rfl
      | false =>
        right
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact gapFits_of_lt prev x.key (hprev rfl x List.mem_cons_self)
    · show (⟨if first = true then (getV src at_).value else prev + (getV src at_).value + 1,
          (getV src (getV src at_).next).value,
          (getV src (getV src (getV src at_).next).next).value⟩ : LwwElem) ::
        lwwAt src false (if first = true then (getV src at_).value else prev + (getV src at_).value + 1)
          (getV src (getV src (getV src at_).next).next).next xs.length = x :: xs
      rw [g1]
      simp only [g2, g3, hx, i2]

/-- The set an encoding holds. -/
def lwwsetOf (src : Array UInt8) (n : Nat) : List LwwElem := lwwAt src true 0 (getV src 2).next n

theorem lwwsetOf_length (src : Array UInt8) (n : Nat) : (lwwsetOf src n).length = n := by
  rw [lwwsetOf, lwwAt_length]

/-- **`lwwset_scan` is total, and what it accepts is canonical and
valid**: an accepted input is byte for byte the canonical encoding of the
set it holds, which `lwwset_valid` accepts. -/
theorem lwwset_scan_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (fuel : Nat) (hf : src.size + 15 ≤ fuel) :
    lwwset_scan src fuel = some (.Err .Invalid) ∨
      ∃ n, lwwset_scan src fuel = some (.Ok n) ∧ LwwValid (lwwsetOf src n.toNat) ∧
        src.toList = encLwwSet (lwwsetOf src n.toNat) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨at', ok', prev', i', hl, hiff, hpos⟩ := lscan_loop src hs (getV src (openAt src ENC_LWWSET)) fuel
    (getV src (openAt src ENC_LWWSET)).next true 0 0 (getV_next_le src hs _) (by omega) (fun _ => by omega)
  rw [h0, Nat.sub_zero] at hiff hpos
  unfold lwwset_scan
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
    obtain ⟨ho, hbytes⟩ := openAt_ne_zero src hs ENC_LWWSET (by decide) a0
    obtain ⟨v1, v2⟩ := vals_canon src hs _ _ (getV_next_le src hs _) (by rw [← hpv]; exact hne)
    have hsz := size32_end src hs _ hend
    rw [hpv] at hsz
    rw [ho] at a1 a2 v1 v2 hsz hsc ⊢
    have h22 : (2 : UInt32).toNat = 2 := rfl
    rw [h22] at a1 a2
    have hvb := vals_bytes (valsAt src (getV src 2).next (3 * (getV src 2).value.toNat))
    rw [valsAt_length] at hvb
    have hmax : (getV src 2).value.toNat < 2 ^ 32 := by omega
    have hn : (getV src 2).value.toUInt32.toNat = (getV src 2).value.toNat := by
      rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt hmax
    rw [hn]
    have hT : [1, ENC_LWWSET.toUInt8] = ([1, 7] : List UInt8) := rfl
    rw [hT] at hbytes
    have hcnt : UInt64.ofNat (lwwsetOf src (getV src 2).value.toNat).length = (getV src 2).value := by
      rw [lwwsetOf_length]; exact UInt64.ofNat_toNat
    have hg : lflat true 0 (lwwsetOf src (getV src 2).value.toNat) =
        valsAt src (getV src 2).next (3 * (getV src 2).value.toNat) := lflat_lwwAt src _ true 0 _
    refine ⟨lscan_valid src _ _ hsc, ?_⟩
    apply toList_of_At
    · unfold encLwwSet
      rw [hcnt, hg, At_append, At_append]
      exact ⟨⟨hbytes, a1⟩, At_pos v1 (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)⟩
    · rw [encLwwSet_length, hcnt, hg]; omega
  · left
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- **`lwwset_scan` accepts every canonical encoding** of a valid set, and
reads back the set. -/
theorem lwwset_scan_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (items : Array LwwElem)
    (hval : LwwValid items.toList) (hsrc : src.toList = encLwwSet items.toList) (fuel : Nat)
    (hf : src.size + 15 ≤ fuel) :
    lwwset_scan src fuel = some (.Ok items.size.toUInt32) ∧ lwwsetOf src items.size = items.toList := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h22 : (2 : UInt32).toNat = 2 := rfl
  have hAt := At_of_toList src _ hsrc
  have hsize : src.size = (encLwwSet items.toList).length := by rw [← hsrc, Array.length_toList]
  rw [encLwwSet_length] at hsize
  unfold encLwwSet at hAt
  rw [At_append, At_append] at hAt
  obtain ⟨⟨hA0, hA1⟩, hA2⟩ := hAt
  simp only [Array.length_toList] at hA1 hA2 hsize
  have hvb := vals_bytes (lflat true 0 items.toList)
  rw [lflat_length, Array.length_toList] at hvb
  have hws : items.size < 2 ^ 32 := by omega
  have hT : ([1, 7] : List UInt8) = [1, ENC_LWWSET.toUInt8] := rfl
  have ho := openAt_at src hs ENC_LWWSET (by decide) (hT ▸ hA0)
  have p1 := encV_pos (UInt64.ofNat items.size)
  obtain ⟨n1, g1, hn1⟩ := getV_at src hs 2 (by decide) (UInt64.ofNat items.size) (At_pos hA1 (by simp [h22]))
  have hn1' : n1 ≠ 0 := fun hh => by rw [hh, h00] at hn1; omega
  have hvn : (UInt64.ofNat items.size).toNat = items.size := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hA2' : At src n1.toNat ((lflat true 0 items.toList).flatMap encV) := At_pos hA2 (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨_, v2⟩ := vals_at src hs (lflat true 0 items.toList) n1 hn1' hA2'
  rw [lflat_length, Array.length_toList] at v2
  obtain ⟨hsc, hread⟩ := lscan_of src hs items.toList true 0 n1 hn1' hA2' (fun hh => by cases hh) hval.sorted
    hval.live
  rw [Array.length_toList] at hsc hread
  obtain ⟨at', ok', prev', i', hl, hiff, hpos⟩ := lscan_loop src hs (getV src (openAt src ENC_LWWSET)) fuel
    (getV src (openAt src ENC_LWWSET)).next true 0 0 (getV_next_le src hs _) (by omega) (fun _ => by omega)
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
  refine ⟨?_, by rw [lwwsetOf, g1]; exact hread⟩
  unfold lwwset_scan
  simp only [enc_open_eq, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some, ho, g1, hl,
    Option.pure_def, h32]
  rw [if_pos (by rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hok, hne⟩, hend⟩)]

theorem lfill_loop (src : Array UInt8) (count : UInt32) (fuel : Nat) :
    ∀ (items : Array LwwElem) (at_ : UInt32) (prev : UInt64) (i : UInt32), i.toNat ≤ count.toNat →
    (count.toNat - i.toNat) + 11 < fuel →
    ∃ items' at' prev' i', lwwset_fill.loop1 items src count at_ prev i fuel = some (items', at', prev', i') ∧
      items'.size = items.size ∧
      ∀ k, items'.getD k default = if i.toNat ≤ k ∧ k < count.toNat ∧ k < items.size
        then (lwwAt src (i == 0) prev at_ (count.toNat - i.toNat)).getD (k - i.toNat) default
        else items.getD k default := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro items at_ prev i hi hf
    unfold lwwset_fill.loop1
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
        (items.setIfInBounds i.toNat ⟨if (i == 0) = true then (getV src at_).value
          else prev + (getV src at_).value + 1, (getV src (getV src at_).next).value,
          (getV src (getV src (getV src at_).next).next).value⟩)
        (getV src (getV src (getV src at_).next).next).next
        (if (i == 0) = true then (getV src at_).value else prev + (getV src at_).value + 1) (i + 1)
        (by omega) (by omega)
      refine ⟨items', at', prev', i', heq, by rw [hsz, Array.size_setIfInBounds], fun k => ?_⟩
      rw [hread k, getD_set, Array.size_setIfInBounds, hm', hnz, hi1, hm]
      simp only [lwwAt]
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

/-- **What `lwwset_fill` stores**: the set the encoding holds at
`items[0:count]`, the storage after it as it was. -/
theorem lwwset_fill_spec (src : Array UInt8) (items : Array LwwElem) (count : UInt32)
    (hfit : count.toNat ≤ items.size) (fuel : Nat) (hf : count.toNat + 12 ≤ fuel) :
    ∃ items', lwwset_fill items src count fuel = some ((), items') ∧
      items'.toList = lwwsetOf src count.toNat ++ items.toList.drop count.toNat := by
  have h00 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨items', at', prev', i', heq, hsz, hread⟩ := lfill_loop src count fuel items (getV src 2).next 0 0
    (by simp) (by rw [h00]; omega)
  have heq' : lwwset_fill.loop1 items src count (getV src ENC_HEAD).next 0 0 fuel =
      some (items', at', prev', i') := heq
  unfold lwwset_fill
  simp only [enc_get_eq src _ fuel (by omega), heq', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨items', rfl, ?_⟩
  have hl := lwwsetOf_length src count.toNat
  have hb : ((0 : UInt32) == 0) = true := rfl
  have := prefix_toList items items' default (lwwsetOf src count.toNat)
    (fun k => (lwwsetOf src count.toNat).getD k default) hsz (by omega)
    (fun k hk => list_getD_some _ _ k hk) (fun k => by
      rw [hread k, h00, hl, hb]
      by_cases hk : k < count.toNat
      · rw [if_pos (by omega), if_pos hk]; rfl
      · rw [if_neg (by omega), if_neg hk])
  rw [this, hl]

/-- **`lwwset_decode`, every outcome**, given what the scan returned: its
error with the storage as it was; `Err(.Full)` with the storage as it was
when the set does not fit; otherwise the count, the set at
`items[0:count]` and the storage after it as it was. -/
theorem lwwset_decode_spec (items : Array LwwElem) (src : Array UInt8) (hit : items.size < 2 ^ 32)
    (fuel : Nat) (hf : items.size + 12 ≤ fuel) (r0 : Result_u32_Error)
    (hscan : lwwset_scan src fuel = some r0) :
    (∀ e, r0 = .Err e → lwwset_decode items src fuel = some (.Err e, items)) ∧
    (∀ n, r0 = .Ok n → items.size < n.toNat → lwwset_decode items src fuel = some (.Err .Full, items)) ∧
    (∀ n, r0 = .Ok n → n.toNat ≤ items.size → ∃ items',
      lwwset_decode items src fuel = some (.Ok n, items') ∧
      items'.toList = lwwsetOf src n.toNat ++ items.toList.drop n.toNat) := by
  unfold lwwset_decode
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
    obtain ⟨items', e1, h1⟩ := lwwset_fill_spec src items n hle fuel (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, e1, Option.pure_def, Option.bind_some]
    exact ⟨items', rfl, h1⟩

/-- **The LWW-Element-Set round trip through the extracted functions.**
For a valid array and a destination that holds its encoding,
`lwwset_encode` returns the length `n`, and `lwwset_decode` of exactly the
`n` bytes written, into storage that holds the set, returns the count and
stores the set at the front. -/
theorem lwwset_encode_decode (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (items : Array LwwElem)
    (hws : items.size < 2 ^ 32) (hval : LwwValid items.toList)
    (hfit : (encLwwSet items.toList).length ≤ dst.size) (items2 : Array LwwElem) (h2 : items2.size < 2 ^ 32)
    (hcap : items.size ≤ items2.size) (fuel : Nat) (hf : dst.size + items2.size + 15 ≤ fuel) :
    ∃ n dst' items', lwwset_encode dst items fuel = some (.Ok n, dst') ∧
      n.toNat = (encLwwSet items.toList).length ∧
      lwwset_decode items2 (dst'.extract 0 n.toNat) fuel = some (.Ok items.size.toUInt32, items') ∧
      items'.toList = items.toList ++ items2.toList.drop items.size := by
  obtain ⟨r, dst', heq, hcases⟩ := lwwset_encode_spec dst hs items hws fuel (by omega)
  rcases hcases with ⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨_, n, hr, hn, hw⟩
  · exact absurd hval hbad
  · omega
  · have hsrc := extract_of_wrote dst dst' _ hw
    rw [← hn] at hsrc
    have hsz : (dst'.extract 0 n.toNat).size ≤ dst.size := by rw [Array.size_extract, hw.1]; omega
    obtain ⟨hscan, hset⟩ := lwwset_scan_encoded (dst'.extract 0 n.toNat) (by omega) items hval hsrc fuel
      (by omega)
    obtain ⟨_, _, hok⟩ := lwwset_decode_spec items2 (dst'.extract 0 n.toNat) h2 fuel (by omega) _ hscan
    have h32 := ofNat32_toNat items.size hws
    obtain ⟨items', hdec, hlist⟩ := hok _ rfl (by rw [h32]; exact hcap)
    rw [h32, hset] at hlist
    exact ⟨n, dst', items', by rw [heq, hr], hn, hdec, hlist⟩

end Oak.Stdlib.Crdt.CodecRefinement
