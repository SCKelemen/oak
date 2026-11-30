import Oak.Stdlib.CrdtSyncCanonRefinement

/-!
# Oak.Stdlib.CrdtCodecEncodeRefinement — the dot-store encoder writes the canonical bytes

`CrdtCodecLaws.lean` proves the codec's laws on a hand-written model. This
module and `CrdtCodecDecodeRefinement.lean` are over the extracted
`dots_size`, `dots_put`, `dots_encode`, `dots_scan`, `dots_fill` and
`dots_decode` of `stdlib/crdt_codec.oak` (`CrdtExtracted.lean`), for every
input, by induction over the fuel of each extracted loop.

The byte-list model is defined once, here: `encDots es vv cloud` is the
header (version 1, type 8, the three counts as LEB128), the vector and the
cloud as little-endian eight-byte words (`encW`), then each entry as the
`encEntry` of `CrdtSyncWireRefinement.lean` with its key replaced by the
difference from the key before it (`gaps`).

* `enc_word_eq`, `wordN_at`, `wordN_canon`: `enc_word` reads the
  little-endian word at a position; the eight bytes there are the encoding
  of the word read, so a fixed-width word has one encoding.
* `enc_put_word_spec`: `enc_put_word` writes the eight bytes and nothing
  else.
* `dots_put_spec`: where the canonical bytes fit, `dots_put` writes exactly
  them from position 0, returns their length, and leaves every later byte
  as it was (`Wrote`). No validity is assumed.
* `dots_size_spec`: `dots_size` is the length of the canonical bytes.
* `dots_encode_spec`: every outcome of `dots_encode`. A state `dots_valid`
  refuses is `Err(.Invalid)` and a destination shorter than the canonical
  bytes is `Err(.Full)`, both with the destination returned as it was;
  otherwise the canonical bytes are written and their length returned.

Lengths are `u32` in Oak: each array length below `2 ^ 32` is a hypothesis.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.CodecRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.SyncRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## Fixed-width words -/

/-- Byte `k` of a word, least significant first. -/
def wbyte (w : UInt64) (k : Nat) : UInt8 := (w.toNat / 256 ^ k % 256).toUInt8

/-- The eight bytes of a word, little-endian (`enc_put_word`). -/
def encW (w : UInt64) : List UInt8 := (List.range 8).map (wbyte w)

theorem encW_length (w : UInt64) : (encW w).length = 8 := by simp [encW]

theorem wbyte_toNat (w : UInt64) (k : Nat) : (wbyte w k).toNat = w.toNat / 256 ^ k % 256 :=
  ofNat8_toNat _ (Nat.mod_lt _ (by decide))

/-- The value of the top `c` bytes of the eight at `o`. -/
def hiN (src : Array UInt8) (o : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => hiN src o c * 256 + (src.getD (o + (7 - c)) 0).toNat

theorem hiN_lt (src : Array UInt8) (o : Nat) : ∀ c, hiN src o c < 256 ^ c := by
  intro c
  induction c with
  | zero => simp [hiN]
  | succ c ih =>
    have := (src.getD (o + (7 - c)) 0).toNat_lt
    simp only [hiN, Nat.pow_succ]
    omega

/-- The word stored little-endian in the eight bytes at `o` (`enc_word`). -/
def wordN (src : Array UInt8) (o : Nat) : UInt64 := UInt64.ofNat (hiN src o 8)

theorem wordN_toNat (src : Array UInt8) (o : Nat) : (wordN src o).toNat = hiN src o 8 := by
  have := hiN_lt src o 8
  unfold wordN
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem hiN_eight (src : Array UInt8) (o : Nat) :
    hiN src o 8 = (src.getD o 0).toNat + (src.getD (o + 1) 0).toNat * 256 +
      (src.getD (o + 2) 0).toNat * 65536 + (src.getD (o + 3) 0).toNat * 16777216 +
      (src.getD (o + 4) 0).toNat * 4294967296 + (src.getD (o + 5) 0).toNat * 1099511627776 +
      (src.getD (o + 6) 0).toNat * 281474976710656 + (src.getD (o + 7) 0).toNat * 72057594037927936 := by
  simp only [hiN, Nat.sub_self, Nat.add_zero, Nat.reduceSub]
  omega

theorem word_loop (src : Array UInt8) (at_ : UInt32) (hat : at_.toNat + 8 ≤ 2 ^ 32) (fuel : Nat) :
    ∀ (value : UInt64) (i : UInt32), i.toNat ≤ 8 → value.toNat = hiN src at_.toNat (8 - i.toNat) →
    i.toNat < fuel →
    enc_word.loop1 src at_ value i fuel = some (wordN src at_.toNat, 0) := by
  induction fuel with
  | zero => intro _ i _ _ hf; omega
  | succ fuel ih =>
    intro value i hi hv hf
    unfold enc_word.loop1
    have h0 : (0 : UInt32).toNat = 0 := rfl
    by_cases hc : i > 0
    · have hpos : 1 ≤ i.toNat := by
        have : (0 : UInt32) < i := hc
        rw [UInt32.lt_iff_toNat_lt, h0] at this; omega
      have hp := toNat_pred i hpos
      simp only [hc, decide_true, ↓reduceIte]
      have hidx : (at_ + (i - 1)).toNat = at_.toNat + (7 - (8 - i.toNat)) := by
        rw [UInt32.toNat_add, hp, Nat.mod_eq_of_lt (by omega)]; omega
      have hlt := hiN_lt src at_.toNat (8 - i.toNat)
      have hpow : 256 ^ (8 - i.toNat) ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have hb := (src.getD (at_ + (i - 1)).toNat 0).toNat_lt
      apply ih _ _ (by omega) _ (by omega)
      rw [hp, show 8 - (i.toNat - 1) = (8 - i.toNat) + 1 by omega]
      simp only [hiN]
      rw [← hidx, ← hv, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt8.toNat_toUInt32,
        show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by rw [hv]; omega), show (2 : Nat) ^ 8 = 256 from rfl,
        show value.toNat * 256 = value.toNat <<< 8 by rw [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    · have hz : i = 0 := by
        apply UInt32.toNat.inj
        have : ¬ (0 : UInt32) < i := hc
        rw [UInt32.lt_iff_toNat_lt, h0] at this; rw [h0]; omega
      subst hz
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : value = wordN src at_.toNat := by
        apply UInt64.toNat.inj
        rw [hv, wordN_toNat]; rfl
      rw [this]; rfl

/-- **`enc_word` reads the little-endian word at its position.** -/
theorem enc_word_eq (src : Array UInt8) (at_ : UInt32) (hat : at_.toNat + 8 ≤ 2 ^ 32) (fuel : Nat)
    (hf : 9 ≤ fuel) : enc_word src at_ fuel = some (wordN src at_.toNat) := by
  have h := word_loop src at_ hat fuel 0 8 (by decide) (by rfl) (by show 8 < fuel; omega)
  unfold enc_word
  simp only [h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- A word that is in place is the word read. -/
theorem wordN_at (src : Array UInt8) (o : Nat) (w : UInt64) (h : At src o (encW w)) : wordN src o = w := by
  have hb : ∀ k, k < 8 → (src.getD (o + k) 0).toNat = w.toNat / 256 ^ k % 256 := by
    intro k hk
    have := h.2 k (by rw [encW_length]; exact hk)
    rw [encW, List.getElem?_map, List.getElem?_range hk] at this
    rw [← Option.some.inj this, wbyte_toNat]
  apply UInt64.toNat.inj
  rw [wordN_toNat, hiN_eight]
  have b0 := hb 0 (by omega)
  have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega)
  have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega)
  have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega)
  have b7 := hb 7 (by omega)
  simp only [Nat.add_zero, Nat.reducePow, Nat.div_one] at b0 b1 b2 b3 b4 b5 b6 b7
  have := w.toNat_lt
  omega

/-- The eight bytes at a position are the encoding of the word read there:
a fixed-width word has one encoding. -/
theorem wordN_canon (src : Array UInt8) (o : Nat) (h : o + 8 ≤ src.size) : At src o (encW (wordN src o)) := by
  refine ⟨by rw [encW_length]; exact h, fun j hj => ?_⟩
  rw [encW_length] at hj
  rw [encW, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.some.injEq]
  apply UInt8.toNat.inj
  rw [wbyte_toNat, wordN_toNat, hiN_eight]
  have b0 := (src.getD o 0).toNat_lt
  have b1 := (src.getD (o + 1) 0).toNat_lt
  have b2 := (src.getD (o + 2) 0).toNat_lt
  have b3 := (src.getD (o + 3) 0).toNat_lt
  have b4 := (src.getD (o + 4) 0).toNat_lt
  have b5 := (src.getD (o + 5) 0).toNat_lt
  have b6 := (src.getD (o + 6) 0).toNat_lt
  have b7 := (src.getD (o + 7) 0).toNat_lt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals simp only [Nat.add_zero, Nat.reducePow, Nat.div_one]
  all_goals omega

theorem put_word_loop (w : UInt64) (o : UInt32) (fuel : Nat) :
    ∀ (dst : Array UInt8) (i : UInt32) (rest : UInt64), i.toNat ≤ 8 →
    rest.toNat = w.toNat / 256 ^ i.toNat → o.toNat + 8 ≤ dst.size → dst.size < 2 ^ 32 → 8 - i.toNat < fuel →
    ∃ dst' rest' i', enc_put_word.loop1 dst o rest i fuel = some (dst', rest', i') ∧ dst'.size = dst.size ∧
      ∀ j, dst'.getD j 0 = if o.toNat + i.toNat ≤ j ∧ j < o.toNat + 8
        then wbyte w (j - o.toNat) else dst.getD j 0 := by
  induction fuel with
  | zero => intro _ i _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i rest hi hrest hfit hs hf
    unfold enc_put_word.loop1
    have h8 : (8 : UInt32).toNat = 8 := rfl
    by_cases hc : i < 8
    · have hlt : i.toNat < 8 := by rw [UInt32.lt_iff_toNat_lt, h8] at hc; exact hc
      simp only [hc, decide_true, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      have hidx : (o + i).toNat = o.toNat + i.toNat := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hbyte : (rest &&& 255).toUInt8 = wbyte w i.toNat := by
        apply UInt8.toNat.inj
        rw [wbyte_toNat, UInt64.toNat_toUInt8, UInt64.toNat_and, hrest,
          show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hrest' : (rest >>> 8).toNat = w.toNat / 256 ^ (i + 1).toNat := by
        rw [UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow,
          show (2 : Nat) ^ 8 = 256 from rfl, hrest, hi1, Nat.div_div_eq_div_mul, Nat.pow_succ]
      obtain ⟨dst', rest', i', heq, hsz, hread⟩ := ih (dst.setIfInBounds (o + i).toNat (rest &&& 255).toUInt8)
        (i + 1) (rest >>> 8) (by omega) hrest' (by rw [Array.size_setIfInBounds]; exact hfit)
        (by rw [Array.size_setIfInBounds]; exact hs) (by omega)
      refine ⟨dst', rest', i', heq, by rw [hsz, Array.size_setIfInBounds], fun j => ?_⟩
      rw [hread j, getD_set, hbyte, hidx, hi1]
      by_cases hj : o.toNat + (i.toNat + 1) ≤ j ∧ j < o.toNat + 8
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj]
        by_cases hji : o.toNat + i.toNat = j
        · rw [if_pos ⟨hji, by omega⟩, if_pos (by omega)]
          congr 1; omega
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hge : 8 ≤ i.toNat := by
        rw [UInt32.lt_iff_toNat_lt, h8] at hc; omega
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨dst, rest, i, rfl, rfl, fun j => by rw [if_neg (by omega)]⟩

/-- **What `enc_put_word` writes.** Where eight bytes fit `dst` from `o` on,
it returns `o + 8`, writes the word little-endian there, and leaves every
other byte as it was. -/
theorem enc_put_word_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (o : UInt32) (w : UInt64)
    (hfit : o.toNat + 8 ≤ dst.size) (fuel : Nat) (hf : 9 ≤ fuel) :
    ∃ nx dst', enc_put_word dst o w fuel = some (nx, dst') ∧ nx.toNat = o.toNat + 8 ∧
      dst'.size = dst.size ∧
      ∀ j, dst'.getD j 0 = if o.toNat ≤ j ∧ j < o.toNat + 8 then wbyte w (j - o.toNat) else dst.getD j 0 := by
  obtain ⟨dst', rest', i', heq, hsz, hread⟩ := put_word_loop w o fuel dst 0 w (by decide)
    (by simp) hfit hs (by show 8 - 0 < fuel; omega)
  unfold enc_put_word
  simp only [heq, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨_, _, rfl, ?_, hsz, fun j => ?_⟩
  · rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by have : (8 : UInt32).toNat = 8 := rfl; omega)
  · rw [hread j]; simp

/-! ## The bytes of a dot store -/

/-- The entries as the codec writes them: each key as its difference from
the key before it (`prev`; zero before the first). -/
def gaps : UInt64 → List Dotted → List Dotted
  | _, [] => []
  | prev, e :: es => ⟨e.key - prev, e.dot⟩ :: gaps e.key es

/-- The entries the codec reads: the running sum of the key differences. -/
def sums : UInt64 → List Dotted → List Dotted
  | _, [] => []
  | key, d :: ds => ⟨key + d.key, d.dot⟩ :: sums (key + d.key) ds

theorem gaps_length (es : List Dotted) : ∀ k, (gaps k es).length = es.length := by
  induction es with
  | nil => intro _; rfl
  | cons e es ih => intro k; simp [gaps, ih]

theorem sums_length (ds : List Dotted) : ∀ k, (sums k ds).length = ds.length := by
  induction ds with
  | nil => intro _; rfl
  | cons d ds ih => intro k; simp [sums, ih]

theorem sums_gaps (es : List Dotted) : ∀ k, sums k (gaps k es) = es := by
  induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro k
    have h : k + (e.key - k) = e.key := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
    simp only [gaps, sums, h, ih]

theorem gaps_sums (ds : List Dotted) : ∀ k, gaps k (sums k ds) = ds := by
  induction ds with
  | nil => intro _; rfl
  | cons d ds ih =>
    intro k
    have h : k + d.key - k = d.key := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
    simp only [sums, gaps, h, ih]

/-- The header of an encoded dot store: version, type, the three counts. -/
def encHead (actors cloud count : Nat) : List UInt8 :=
  [1, 8] ++ encV (UInt64.ofNat actors) ++ encV (UInt64.ofNat cloud) ++ encV (UInt64.ofNat count)

/-- **The canonical bytes of a dot store** (`docs/spec/106-crdt.md` section
14): the header, the vector and the cloud as little-endian words, then each
entry as its key difference, its dot's actor and its dot's sequence number. -/
def encDots (es : List Dotted) (vv cloud : List UInt64) : List UInt8 :=
  encHead vv.length cloud.length es.length ++ vv.flatMap encW ++ cloud.flatMap encW ++
    (gaps 0 es).flatMap encEntry

theorem flatMap_encW_length (ws : List UInt64) : (ws.flatMap encW).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih, encW_length, List.length_cons]; omega

theorem encHead_length (a c m : Nat) : (encHead a c m).length =
    2 + (encV (UInt64.ofNat a)).length + (encV (UInt64.ofNat c)).length + (encV (UInt64.ofNat m)).length := by
  simp [encHead]; omega

theorem encDots_length (es : List Dotted) (vv cloud : List UInt64) : (encDots es vv cloud).length =
    (encHead vv.length cloud.length es.length).length + 8 * vv.length + 8 * cloud.length +
      ((gaps 0 es).flatMap encEntry).length := by
  simp only [encDots, List.length_append, flatMap_encW_length]

/-! ## Writing -/

/-- `b` is `a` with `L` written at `o` and nothing else changed. -/
def Wrote (a b : Array UInt8) (o : Nat) (L : List UInt8) : Prop :=
  b.size = a.size ∧ At b o L ∧ ∀ j, j < o ∨ o + L.length ≤ j → b.getD j 0 = a.getD j 0

theorem Wrote.refl (a : Array UInt8) (o : Nat) (h : o ≤ a.size) : Wrote a a o [] :=
  ⟨rfl, At_nil a o h, fun _ _ => rfl⟩

theorem Wrote.trans {a b c : Array UInt8} {o p : Nat} {L M : List UInt8} (h1 : Wrote a b o L)
    (h2 : Wrote b c p M) (hp : p = o + L.length) : Wrote a c o (L ++ M) := by
  subst hp
  obtain ⟨s1, a1, f1⟩ := h1
  obtain ⟨s2, a2, f2⟩ := h2
  refine ⟨by rw [s2, s1], (At_append c o L M).mpr ⟨At_frame a1 (by omega) (fun j _ hj => f2 j (Or.inl hj)), a2⟩,
    fun j hj => ?_⟩
  rw [List.length_append] at hj
  rw [f2 j (by omega), f1 j (by omega)]

theorem enc_put_wrote (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (o : UInt32) (v : UInt64)
    (hfit : o.toNat + (encV v).length ≤ dst.size) (fuel : Nat) (hf : 10 ≤ fuel) :
    ∃ nx dst', enc_put dst o v fuel = some (nx, dst') ∧ nx.toNat = o.toNat + (encV v).length ∧
      Wrote dst dst' o.toNat (encV v) := by
  rw [encV_length] at hfit ⊢
  obtain ⟨nx, dst', heq, hnx, hsz, hread⟩ := enc_put_spec dst hs o v hfit fuel hf
  refine ⟨nx, dst', heq, hnx, hsz, ⟨by rw [encV_length, hsz]; exact hfit, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [encV_length] at hj
    rw [hread, if_pos (by omega), encV, List.getElem?_map, List.getElem?_range hj, Nat.add_sub_cancel_left]
    rfl
  · rw [encV_length] at hj
    rw [hread, if_neg (by omega)]

theorem enc_put_word_wrote (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (o : UInt32) (w : UInt64)
    (hfit : o.toNat + 8 ≤ dst.size) (fuel : Nat) (hf : 9 ≤ fuel) :
    ∃ nx dst', enc_put_word dst o w fuel = some (nx, dst') ∧ nx.toNat = o.toNat + 8 ∧
      Wrote dst dst' o.toNat (encW w) := by
  obtain ⟨nx, dst', heq, hnx, hsz, hread⟩ := enc_put_word_spec dst hs o w hfit fuel hf
  refine ⟨nx, dst', heq, hnx, hsz, ⟨by rw [encW_length, hsz]; exact hfit, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [encW_length] at hj
    rw [hread, if_pos (by omega), encW, List.getElem?_map, List.getElem?_range hj, Nat.add_sub_cancel_left]
    rfl
  · rw [encW_length] at hj
    rw [hread, if_neg (by omega)]

theorem open_put_wrote (dst : Array UInt8) (tag : UInt32) (h : 2 ≤ dst.size) (fuel : Nat) :
    ∃ dst', enc_open_put dst tag fuel = some (2, dst') ∧ Wrote dst dst' 0 [1, tag.toUInt8] := by
  refine ⟨_, rfl, by simp, ⟨by simp; omega, fun j hj => ?_⟩, fun j hj => ?_⟩
  · have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj' with rfl | rfl
    · simp only [Nat.zero_add, List.getElem?_cons_zero, Option.some.injEq]
      rw [getD_set, if_neg (by omega), getD_set, if_pos ⟨rfl, by omega⟩]; rfl
    · simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
      rw [getD_set, if_pos ⟨rfl, by rw [Array.size_setIfInBounds]; omega⟩]
  · have hj' : 2 ≤ j := by simp at hj; omega
    rw [getD_set, getD_set, if_neg (by omega), if_neg (by omega)]

/-- The first two loops of `dots_put`: a run of words. -/
theorem put_words_loop (ws : Array UInt64) (fuel : Nat) :
    ∀ (dst : Array UInt8) (at_ i : UInt32), i.toNat ≤ ws.size → ws.size < 2 ^ 32 →
    at_.toNat + 8 * (ws.size - i.toNat) ≤ dst.size → dst.size < 2 ^ 32 → (ws.size - i.toNat) + 9 < fuel →
    ∃ dst' at' i', dots_put.loop1 dst ws at_ i fuel = some (dst', at', i') ∧
      at'.toNat = at_.toNat + 8 * (ws.size - i.toNat) ∧
      Wrote dst dst' at_.toNat ((ws.toList.drop i.toNat).flatMap encW) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst at_ i hi hws hfit hs hf
    unfold dots_put.loop1
    by_cases hc : i.toNat < ws.size
    · have hcd : decide (i < ws.size.toUInt32) = true := decide_eq_true ((lt_size_iff ws hws i).mpr hc)
      simp only [hcd, ↓reduceIte]
      obtain ⟨nx, d1, e1, hnx, w1⟩ := enc_put_word_wrote dst hs at_ (ws.getD i.toNat 0) (by omega) fuel (by omega)
      have hi1 := toNat_succ i (by omega)
      obtain ⟨dst', at', i', e2, hat', w2⟩ := ih d1 nx (i + 1) (by omega) hws (by rw [w1.1]; omega)
        (by rw [w1.1]; exact hs) (by omega)
      simp only [e1, Option.bind_eq_bind, Option.bind_some, e2]
      refine ⟨dst', at', i', rfl, by omega, ?_⟩
      rw [drop_cons_getD ws i.toNat 0 hc, List.flatMap_cons, ← hi1]
      exact w1.trans w2 (by rw [encW_length]; exact hnx)
    · have hcd : decide (i < ws.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff ws hws i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, at_, i, rfl, by omega, ?_⟩
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      exact Wrote.refl dst _ (by omega)

theorem put_loop2_eq (cloud : Array UInt64) (fuel : Nat) : ∀ (dst : Array UInt8) (at_ i : UInt32),
    dots_put.loop2 dst cloud at_ i fuel = dots_put.loop1 dst cloud at_ i fuel := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro dst at_ i
    unfold dots_put.loop2 dots_put.loop1
    simp only [ih]

/-- The key before position `i`: zero before the first. -/
def prevKey (es : Array Dotted) (i : Nat) : UInt64 := if i = 0 then 0 else (es.getD (i - 1) default).key

/-- The bytes of the entries from position `i` on. -/
def entryBytes (es : Array Dotted) (i : Nat) : List UInt8 :=
  (gaps (prevKey es i) (es.toList.drop i)).flatMap encEntry

theorem entryBytes_end (es : Array Dotted) (i : Nat) (h : es.size ≤ i) : entryBytes es i = [] := by
  unfold entryBytes
  rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

/-- The entry at `i` as the codec writes it. -/
def gapAt (es : Array Dotted) (i : Nat) : Dotted :=
  ⟨(es.getD i default).key - prevKey es i, (es.getD i default).dot⟩

theorem entryBytes_step (es : Array Dotted) (i : Nat) (h : i < es.size) :
    entryBytes es i = encEntry (gapAt es i) ++ entryBytes es (i + 1) := by
  unfold entryBytes
  rw [drop_cons_getD es i default h]
  have : prevKey es (i + 1) = (es.getD i default).key := by simp [prevKey]
  simp only [gaps, List.flatMap_cons, this]
  rfl

theorem gap_key (es : Array Dotted) (i : UInt32) :
    (if (i == 0) = true then (es.getD i.toNat default).key
      else (es.getD i.toNat default).key - (es.getD (i - 1).toNat default).key) = (gapAt es i.toNat).key := by
  have h0 : (0 : UInt32).toNat = 0 := rfl
  by_cases hz : i = 0
  · subst hz; simp [gapAt, prevKey, h0]
  · have hpos : 1 ≤ i.toNat := by
      apply Nat.pos_of_ne_zero
      intro h; exact hz (UInt32.toNat.inj h)
    have hb : (i == 0) = false := beq_false_of_ne hz
    simp only [hb, Bool.false_eq_true, ↓reduceIte, gapAt, prevKey, toNat_pred i hpos]
    rw [if_neg (by omega)]

/-- The third loop of `dots_put`: the entries. -/
theorem put_entries_loop (es : Array Dotted) (fuel : Nat) :
    ∀ (dst : Array UInt8) (at_ i : UInt32), i.toNat ≤ es.size → es.size < 2 ^ 32 →
    at_.toNat + (entryBytes es i.toNat).length ≤ dst.size → dst.size < 2 ^ 32 →
    (es.size - i.toNat) + 10 < fuel →
    ∃ dst' at' i', dots_put.loop3 dst es at_ i fuel = some (dst', at', i') ∧
      at'.toNat = at_.toNat + (entryBytes es i.toNat).length ∧
      Wrote dst dst' at_.toNat (entryBytes es i.toNat) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst at_ i hi hes hfit hs hf
    unfold dots_put.loop3
    by_cases hc : i.toNat < es.size
    · have hcd : decide (i < es.size.toUInt32) = true := decide_eq_true ((lt_size_iff es hes i).mpr hc)
      simp only [hcd, ↓reduceIte, gap_key, MergeRefinement.dot_actor_eq, MergeRefinement.dot_seq_eq,
        Option.bind_eq_bind, Option.bind_some]
      rw [entryBytes_step es i.toNat hc, List.length_append, encEntry_length] at hfit
      have ha : (dotActor (es.getD i.toNat default).dot).toUInt64 = actorOf (gapAt es i.toNat) := rfl
      have hq : dotSeq (es.getD i.toNat default).dot = dseq (gapAt es i.toNat).dot := rfl
      rw [ha, hq]
      obtain ⟨n1, d1, e1, hn1, w1⟩ := enc_put_wrote dst hs at_ (gapAt es i.toNat).key (by omega) fuel (by omega)
      obtain ⟨n2, d2, e2, hn2, w2⟩ := enc_put_wrote d1 (by rw [w1.1]; exact hs) n1 (actorOf (gapAt es i.toNat))
        (by rw [w1.1]; omega) fuel (by omega)
      obtain ⟨n3, d3, e3, hn3, w3⟩ := enc_put_wrote d2 (by rw [w2.1, w1.1]; exact hs) n2
        (dseq (gapAt es i.toNat).dot) (by rw [w2.1, w1.1]; omega) fuel (by omega)
      have hi1 := toNat_succ i (by omega)
      obtain ⟨dst', at', i', e4, hat', w4⟩ := ih d3 n3 (i + 1) (by omega) hes
        (by rw [w3.1, w2.1, w1.1, hi1]; omega) (by rw [w3.1, w2.1, w1.1]; exact hs) (by omega)
      simp only [e1, e2, e3, e4, Option.bind_some]
      rw [hi1] at hat' w4
      refine ⟨dst', at', i', rfl, ?_, ?_⟩
      · rw [entryBytes_step es i.toNat hc, List.length_append, encEntry_length]; omega
      · rw [entryBytes_step es i.toNat hc]
        have w123 : Wrote dst d3 at_.toNat (encEntry (gapAt es i.toNat)) :=
          (w1.trans w2 hn1).trans w3 (by rw [List.length_append]; omega)
        exact w123.trans w4 (by rw [encEntry_length]; omega)
    · have hcd : decide (i < es.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff es hes i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      rw [entryBytes_end es i.toNat (by omega)] at hfit ⊢
      exact ⟨dst, at_, i, rfl, rfl, Wrote.refl dst _ (by simpa using hfit)⟩

theorem cnt_eq {α : Type} (xs : Array α) (h : xs.size < 2 ^ 32) :
    xs.size.toUInt32.toUInt64 = UInt64.ofNat xs.toList.length := by
  apply UInt64.toNat.inj
  rw [UInt32.toNat_toUInt64, size_toUInt32 xs h, UInt64.toNat_ofNat', Array.length_toList]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem entryBytes_zero (es : Array Dotted) : entryBytes es 0 = (gaps 0 es.toList).flatMap encEntry := by
  simp [entryBytes, prevKey]

/-- **What `dots_put` writes.** Where the canonical bytes of the state fit
`dst`, `dots_put` returns their length, writes exactly them from position
0, and leaves every byte after them as it was. No validity is assumed: the
bytes are a function of the three arrays. -/
theorem dots_put_spec (dst : Array UInt8) (entries : Array Dotted) (vv cloud : Array UInt64)
    (hs : dst.size < 2 ^ 32) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32)
    (hfit : (encDots entries.toList vv.toList cloud.toList).length ≤ dst.size) (fuel : Nat)
    (hf : entries.size + vv.size + cloud.size + 12 ≤ fuel) :
    ∃ nx dst', dots_put dst entries vv cloud fuel = some (nx, dst') ∧
      nx.toNat = (encDots entries.toList vv.toList cloud.toList).length ∧
      Wrote dst dst' 0 (encDots entries.toList vv.toList cloud.toList) := by
  rw [encDots_length, encHead_length, ← entryBytes_zero] at hfit
  simp only [Array.length_toList] at hfit
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h22 : (2 : UInt32).toNat = 2 := rfl
  obtain ⟨d0, e0, w0⟩ := open_put_wrote dst ENC_DOTS (by omega) fuel
  have s0 : d0.size = dst.size := w0.1
  obtain ⟨n1, d1, e1, hn1, w1⟩ := enc_put_wrote d0 (by omega) 2 (UInt64.ofNat vv.size)
    (by rw [h22]; omega) fuel (by omega)
  have s1 : d1.size = dst.size := by rw [w1.1, s0]
  obtain ⟨n2, d2, e2, hn2, w2⟩ := enc_put_wrote d1 (by omega) n1 (UInt64.ofNat cloud.size) (by omega) fuel
    (by omega)
  have s2 : d2.size = dst.size := by rw [w2.1, s1]
  obtain ⟨n3, d3, e3, hn3, w3⟩ := enc_put_wrote d2 (by omega) n2 (UInt64.ofNat entries.size) (by omega) fuel
    (by omega)
  have s3 : d3.size = dst.size := by rw [w3.1, s2]
  obtain ⟨d4, n4, i4, e4, hn4, w4⟩ := put_words_loop vv fuel d3 n3 0 (by simp) hv (by rw [h00]; omega)
    (by omega) (by rw [h00]; omega)
  have s4 : d4.size = dst.size := by rw [w4.1, s3]
  obtain ⟨d5, n5, i5, e5, hn5, w5⟩ := put_words_loop cloud fuel d4 n4 0 (by simp) hcl (by rw [h00]; omega)
    (by omega) (by rw [h00]; omega)
  have s5 : d5.size = dst.size := by rw [w5.1, s4]
  rw [h00] at hn4 hn5 w4 w5
  obtain ⟨d6, n6, i6, e6, hn6, w6⟩ := put_entries_loop entries fuel d5 n5 0 (by simp) he (by rw [h00]; omega)
    (by omega) (by rw [h00]; omega)
  rw [h00] at hn6 w6
  rw [h22] at hn1 w1
  simp only [List.drop_zero] at w4 w5
  have hT : [1, ENC_DOTS.toUInt8] = ([1, 8] : List UInt8) := rfl
  rw [hT] at w0
  have wA := w0.trans w1 (by simp)
  have wB := wA.trans w2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have wC := wB.trans w3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have wD := wC.trans w4 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have wE := wD.trans w5 (by
    simp only [List.length_append, List.length_cons, List.length_nil, flatMap_encW_length,
      Array.length_toList]; omega)
  have wF := wE.trans w6 (by
    simp only [List.length_append, List.length_cons, List.length_nil, flatMap_encW_length,
      Array.length_toList]; omega)
  rw [entryBytes_zero] at wF hn6
  unfold dots_put
  simp only [e0, cnt_eq vv hv, cnt_eq cloud hcl, cnt_eq entries he, Array.length_toList, e1, e2, e3, e4,
    put_loop2_eq, e5, e6, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n6, d6, rfl, ?_, ?_⟩
  · rw [encDots_length, encHead_length]
    simp only [Array.length_toList]; omega
  · simpa only [encDots, encHead, Array.length_toList] using wF

/-- The worked example of `docs/spec/106-crdt.md` section 14: two actors,
7 under the dots (0, 1) and (1, 3), 9 under (1, 2), the vector (1, 3) and
an empty cloud. -/
theorem encDots_example :
    encDots [⟨7, 1⟩, ⟨7, 281474976710659⟩, ⟨9, 281474976710658⟩] [1, 3] [] =
      [0x01, 0x08, 0x02, 0x00, 0x03,
       0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x07, 0x00, 0x01,
       0x00, 0x01, 0x03,
       0x02, 0x01, 0x02] := by decide +kernel

/-! ## The size and the encoder -/

theorem size_entries_loop (es : Array Dotted) (fuel : Nat) :
    ∀ (size : UInt64) (i : UInt32), i.toNat ≤ es.size → es.size < 2 ^ 32 →
    size.toNat + 30 * (es.size - i.toNat) < 2 ^ 64 → (es.size - i.toNat) + 10 < fuel →
    ∃ size' i', dots_size.loop1 es size i fuel = some (size', i') ∧
      size'.toNat = size.toNat + (entryBytes es i.toNat).length := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro size i hi hes hsz hf
    unfold dots_size.loop1
    by_cases hc : i.toNat < es.size
    · have hcd : decide (i < es.size.toUInt32) = true := decide_eq_true ((lt_size_iff es hes i).mpr hc)
      simp only [hcd, ↓reduceIte, gap_key, MergeRefinement.dot_actor_eq, MergeRefinement.dot_seq_eq,
        Option.bind_eq_bind, Option.bind_some]
      have ha : (dotActor (es.getD i.toNat default).dot).toUInt64 = actorOf (gapAt es i.toNat) := rfl
      have hq : dotSeq (es.getD i.toNat default).dot = dseq (gapAt es i.toNat).dot := rfl
      rw [ha, hq]
      obtain ⟨r1, e1, h1⟩ := enc_size_spec (gapAt es i.toNat).key fuel (by omega)
      obtain ⟨r2, e2, h2⟩ := enc_size_spec (actorOf (gapAt es i.toNat)) fuel (by omega)
      obtain ⟨r3, e3, h3⟩ := enc_size_spec (dseq (gapAt es i.toNat).dot) fuel (by omega)
      rw [← encV_length] at h1 h2 h3
      have hle := encEntry_le (gapAt es i.toNat)
      have hlen := encEntry_length (gapAt es i.toNat)
      have hi1 := toNat_succ i (by omega)
      have hnew : (size + r1 + r2 + r3).toNat = size.toNat + (encEntry (gapAt es i.toNat)).length := by
        simp only [UInt64.toNat_add]; omega
      obtain ⟨size', i', e4, h4⟩ := ih (size + r1 + r2 + r3) (i + 1) (by omega) hes (by omega) (by omega)
      simp only [e1, e2, e3, e4, Option.bind_some]
      refine ⟨size', i', rfl, ?_⟩
      rw [h4, hnew, hi1, entryBytes_step es i.toNat hc, List.length_append]; omega
    · have hcd : decide (i < es.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff es hes i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨size, i, rfl, ?_⟩
      rw [entryBytes_end es i.toNat (by omega)]; rfl

/-- **`dots_size` is the length of the canonical bytes.** -/
theorem dots_size_spec (entries : Array Dotted) (vv cloud : Array UInt64) (he : entries.size < 2 ^ 32)
    (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32) (fuel : Nat) (hf : entries.size + 11 ≤ fuel) :
    ∃ n, dots_size entries vv cloud fuel = some n ∧
      n.toNat = (encDots entries.toList vv.toList cloud.toList).length := by
  obtain ⟨r1, e1, h1⟩ := enc_size_spec vv.size.toUInt32.toUInt64 fuel (by omega)
  obtain ⟨r2, e2, h2⟩ := enc_size_spec cloud.size.toUInt32.toUInt64 fuel (by omega)
  obtain ⟨r3, e3, h3⟩ := enc_size_spec entries.size.toUInt32.toUInt64 fuel (by omega)
  rw [← encV_length] at h1 h2 h3
  have t1 := encV_le vv.size.toUInt32.toUInt64
  have t2 := encV_le cloud.size.toUInt32.toUInt64
  have t3 := encV_le entries.size.toUInt32.toUInt64
  have hv' : vv.size.toUInt32.toUInt64.toNat = vv.size := by rw [UInt32.toNat_toUInt64, size_toUInt32 vv hv]
  have hc' : cloud.size.toUInt32.toUInt64.toNat = cloud.size := by
    rw [UInt32.toNat_toUInt64, size_toUInt32 cloud hcl]
  have h2' : ENC_HEAD.toUInt64.toNat = 2 := rfl
  have h8' : DOTS_WORD.toUInt64.toNat = 8 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have hS : (ENC_HEAD.toUInt64 + r1 + r2 + r3 +
      DOTS_WORD.toUInt64 * (vv.size.toUInt32.toUInt64 + cloud.size.toUInt32.toUInt64)).toNat =
      2 + (encV vv.size.toUInt32.toUInt64).length + (encV cloud.size.toUInt32.toUInt64).length +
        (encV entries.size.toUInt32.toUInt64).length + 8 * (vv.size + cloud.size) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, h2', h8', hv', hc']; omega
  obtain ⟨n, i', e4, h4⟩ := size_entries_loop entries fuel _ 0 (by simp) he (by rw [hS, h00]; omega)
    (by rw [h00]; omega)
  unfold dots_size
  simp only [e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n, rfl, ?_⟩
  rw [h4, hS, h00, entryBytes_zero, encDots_length, encHead_length, ← cnt_eq vv hv, ← cnt_eq cloud hcl,
    ← cnt_eq entries he]
  simp only [Array.length_toList]; omega

/-- **`dots_encode`, every outcome.** For arrays and a destination of
`u32` length: a state `dots_valid` refuses is `Err(.Invalid)`; a valid state
whose canonical bytes are longer than `dst` is `Err(.Full)`; in both cases
`dst` is returned as it was. Otherwise the result is the length of the
canonical bytes, they are written from position 0, and every byte after
them is as it was. -/
theorem dots_encode_spec (dst : Array UInt8) (entries : Array Dotted) (vv cloud : Array UInt64)
    (hs : dst.size < 2 ^ 32) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32)
    (fuel : Nat) (hf : entries.size + vv.size + cloud.size + 12 ≤ fuel) :
    ∃ r dst', dots_encode dst entries vv cloud fuel = some (r, dst') ∧
      ((¬ DotsChecked (stateOf entries vv cloud) ∧ r = .Err .Invalid ∧ dst' = dst) ∨
       (DotsChecked (stateOf entries vv cloud) ∧
          dst.size < (encDots entries.toList vv.toList cloud.toList).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (DotsChecked (stateOf entries vv cloud) ∧ ∃ n, r = .Ok n ∧
          n.toNat = (encDots entries.toList vv.toList cloud.toList).length ∧
          Wrote dst dst' 0 (encDots entries.toList vv.toList cloud.toList))) := by
  obtain ⟨ok, e1, hok⟩ := dots_valid_spec entries vv cloud he hv hcl fuel (by omega)
  unfold dots_encode
  simp only [e1, Option.bind_eq_bind, Option.bind_some]
  cases ok with
  | false =>
    refine ⟨_, _, rfl, Or.inl ⟨fun h => ?_, rfl, rfl⟩⟩
    exact absurd (hok.mpr h) (by decide)
  | true =>
    have hchk := hok.mp rfl
    obtain ⟨n, e2, hn⟩ := dots_size_spec entries vv cloud he hv hcl fuel (by omega)
    have hd : dst.size.toUInt32.toUInt64.toNat = dst.size := by
      rw [UInt32.toNat_toUInt64, size_toUInt32 dst hs]
    simp only [e2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
    by_cases hfull : n > dst.size.toUInt32.toUInt64
    · simp only [hfull, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some]
      refine ⟨_, _, rfl, Or.inr (Or.inl ⟨hchk, ?_, rfl, rfl⟩)⟩
      have : dst.size.toUInt32.toUInt64 < n := hfull
      rw [UInt64.lt_iff_toNat_lt, hd, hn] at this
      exact this
    · have hfit : (encDots entries.toList vv.toList cloud.toList).length ≤ dst.size := by
        have : ¬ dst.size.toUInt32.toUInt64 < n := hfull
        rw [UInt64.lt_iff_toNat_lt, hd, hn] at this
        omega
      obtain ⟨nx, dst', e3, hnx, w⟩ := dots_put_spec dst entries vv cloud hs he hv hcl hfit fuel hf
      simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte, e3, Option.pure_def, Option.bind_some]
      exact ⟨_, _, rfl, Or.inr (Or.inr ⟨hchk, nx, rfl, hnx, w⟩)⟩

end Oak.Stdlib.Crdt.CodecRefinement
