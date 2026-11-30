import Oak.Stdlib.CrdtCodecEncodeRefinement

/-!
# Oak.Stdlib.CrdtCodecDecodeRefinement — the dot-store decoder accepts exactly the canonical bytes

Continues `CrdtCodecEncodeRefinement.lean` over the extracted `dots_head`,
`dots_seen`, `dots_scan`, `dots_fill` and `dots_decode` of
`stdlib/crdt_codec.oak`, for every input of `u32` length, against the byte
model `encDots` defined there.

* `headAt_spec`, `headAt_at`: a header `dots_head` reads is the canonical
  header (`Head`), and a canonical header reads.
* `scan_loop1_of`, `scan_loop2_of`: the first two loops of `dots_scan`
  return what the first two loops of `dots_valid` return on the vector and
  the cloud the encoding holds (`vvOf`, `cloudOf`). `dots_seen_spec`:
  `dots_seen`, the binary search over the encoded cloud, decides `ctxHas`
  on them.
* `scan_loop3`: the third loop returns for every input and accepts exactly
  when `Scan3` holds of the entries. `scan3_canon`, `scan3_sorted`,
  `scan3_observed`, `scan3_of` relate `Scan3` to the bytes and to
  `DotsChecked`.
* `dots_scan_spec`: **the scan is total, and what it accepts is canonical
  and valid** — `Accepted`: the input is byte for byte `encDots` of the
  state it holds, and that state is one `dots_valid` accepts.
* `dots_scan_encoded`, `dots_scan_reject`: **the scan accepts every
  canonical encoding of a state `dots_valid` accepts**, so it refuses only
  what is not one.
* `dots_fill_spec`: `dots_fill` stores the state the encoding holds at the
  front of each array and leaves the rest.
* `dots_decode_spec`: every outcome of `dots_decode`, the errors in the
  documented order (`Invalid`, `ShapeMismatch`, `Full`), each returning
  the three arrays as they were.
* `dots_encode_decode`: `decode(encode(s)) = s` through the two extracted
  functions. `dots_decode_encode`: `encode(decode(b)) = b`.

The extraction models an out-of-range read as a default value and an
out-of-range store as no store, so these theorems do not say that the
decoder never traps; they do place every position `dots_scan` and
`dots_fill` read inside `src` (`Head.columns`, `scan3_canon`).
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.CodecRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.SyncRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## Reading: the columns and the header -/

theorem pos8 (at_ i : UInt32) (h : at_.toNat + 8 * i.toNat < 2 ^ 32) :
    (at_ + DOTS_WORD * i).toNat = at_.toNat + 8 * i.toNat := by
  have h8 : DOTS_WORD.toNat = 8 := rfl
  rw [UInt32.toNat_add, UInt32.toNat_mul, h8, Nat.mod_eq_of_lt (a := 8 * i.toNat) (by omega)]
  exact Nat.mod_eq_of_lt h

/-- The `n` words read from position `o` on. -/
def wordsAt (src : Array UInt8) : Nat → Nat → List UInt64
  | _, 0 => []
  | o, n + 1 => wordN src o :: wordsAt src (o + 8) n

theorem wordsAt_length (src : Array UInt8) (n : Nat) : ∀ o, (wordsAt src o n).length = n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro o; simp [wordsAt, ih]

theorem wordsAt_get (src : Array UInt8) (n : Nat) : ∀ o k, k < n →
    (wordsAt src o n)[k]? = some (wordN src (o + 8 * k)) := by
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro o k hk
    cases k with
    | zero => simp [wordsAt]
    | succ k =>
      simp only [wordsAt, List.getElem?_cons_succ]
      rw [ih (o + 8) k (by omega)]
      congr 2; omega

theorem wordsAt_getD (src : Array UInt8) (o n k : Nat) (hk : k < n) :
    (wordsAt src o n).toArray.getD k 0 = wordN src (o + 8 * k) := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, wordsAt_get src n o k hk]; rfl

/-- The words read are in place: a column has one encoding. -/
theorem wordsAt_canon (src : Array UInt8) (n : Nat) : ∀ o, o + 8 * n ≤ src.size →
    At src o ((wordsAt src o n).flatMap encW) := by
  induction n with
  | zero => intro o h; exact At_nil src o (by omega)
  | succ n ih =>
    intro o h
    simp only [wordsAt, List.flatMap_cons]
    rw [At_append, encW_length]
    exact ⟨wordN_canon src o (by omega), ih (o + 8) (by omega)⟩

/-- A column that is in place is the column read. -/
theorem wordsAt_at (src : Array UInt8) (ws : List UInt64) : ∀ o, At src o (ws.flatMap encW) →
    wordsAt src o ws.length = ws := by
  induction ws with
  | nil => intro _ _; rfl
  | cons w ws ih =>
    intro o h
    rw [List.flatMap_cons, At_append, encW_length] at h
    simp only [List.length_cons, wordsAt, wordN_at src o w h.1, ih (o + 8) h.2]

/-- The header `dots_head` builds from the three integers it read. -/
def headOf (src : Array UInt8) (A C M : VarintValue) : DotsHead :=
  let bounded : Bool := ((((M.next != (0 : UInt32)) && (decide (A.value <= (DOT_ACTOR_LIMIT.toUInt64)))) &&
    (decide (C.value <= ((src.size.toUInt32).toUInt64)))) && (decide (M.value <= ((src.size.toUInt32).toUInt64))))
  let columns : UInt64 := (if bounded then ((DOTS_WORD.toUInt64) * (A.value + C.value)) else (0 : UInt64))
  if (bounded && (decide (columns <= (((src.size.toUInt32) - M.next).toUInt64)))) then
    ({ actors := (A.value.toUInt32), cloud := (C.value.toUInt32), count := (M.value.toUInt32), at_ := M.next } : DotsHead)
  else ({ actors := (0 : UInt32), cloud := (0 : UInt32), count := (0 : UInt32), at_ := (0 : UInt32) } : DotsHead)

/-- The position after the type byte, or 0 (`enc_open`). -/
def openAt (src : Array UInt8) (tag : UInt32) : UInt32 :=
  if (((decide ((src.size.toUInt32) >= ENC_HEAD)) && (((src.getD 0 (0 : UInt8)).toUInt32) == ENC_VERSION)) &&
    (((src.getD 1 (0 : UInt8)).toUInt32) == tag)) then ENC_HEAD else (0 : UInt32)

/-- The header of `src` as `dots_head` reads it. -/
def headAt (src : Array UInt8) : DotsHead :=
  headOf src (getV src (openAt src ENC_DOTS)) (getV src (getV src (openAt src ENC_DOTS)).next)
    (getV src (getV src (getV src (openAt src ENC_DOTS)).next).next)

theorem dots_head_eq (src : Array UInt8) (fuel : Nat) (hf : 11 ≤ fuel) :
    dots_head src fuel = some (headAt src) := by
  unfold dots_head
  simp only [enc_open, enc_get_eq src _ fuel hf, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem headOf_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (A C M : VarintValue)
    (hat : (headOf src A C M).at_ ≠ 0) (hM : M.next.toNat ≤ src.size) :
    headOf src A C M = ⟨A.value.toUInt32, C.value.toUInt32, M.value.toUInt32, M.next⟩ ∧ M.next ≠ 0 ∧
      A.value.toNat ≤ 65536 ∧ C.value.toNat ≤ src.size ∧ M.value.toNat ≤ src.size ∧
      M.next.toNat + 8 * (A.value.toNat + C.value.toNat) ≤ src.size := by
  have hN := size_toUInt32 src hs
  have hsz : src.size.toUInt32.toUInt64.toNat = src.size := by rw [UInt32.toNat_toUInt64, hN]
  have hlim : DOT_ACTOR_LIMIT.toUInt64.toNat = 65536 := rfl
  have h8 : DOTS_WORD.toUInt64.toNat = 8 := rfl
  unfold headOf at hat ⊢
  by_cases hb : ((((M.next != (0 : UInt32)) && (decide (A.value <= (DOT_ACTOR_LIMIT.toUInt64)))) &&
    (decide (C.value <= ((src.size.toUInt32).toUInt64)))) && (decide (M.value <= ((src.size.toUInt32).toUInt64)))) = true
  · simp only [hb, Bool.true_and, ↓reduceIte] at hat ⊢
    by_cases hc : DOTS_WORD.toUInt64 * (A.value + C.value) ≤ (src.size.toUInt32 - M.next).toUInt64
    · simp only [hc, decide_true, ↓reduceIte, true_and]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hsz, hlim] at hb
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_mul, UInt64.toNat_add, h8, UInt32.toNat_toUInt64,
        UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hN]; exact hM), hN] at hc
      omega
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hat
      exact absurd rfl hat
  · simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hat
    exact absurd rfl hat

theorem openAt_ne_zero (src : Array UInt8) (hs : src.size < 2 ^ 32) (tag : UInt32) (ht : tag.toNat < 256)
    (h : openAt src tag ≠ 0) : openAt src tag = 2 ∧ At src 0 [1, tag.toUInt8] := by
  have hN := size_toUInt32 src hs
  unfold openAt at h ⊢
  by_cases hc : (((decide ((src.size.toUInt32) >= ENC_HEAD)) && (((src.getD 0 (0 : UInt8)).toUInt32) == ENC_VERSION)) &&
    (((src.getD 1 (0 : UInt8)).toUInt32) == tag)) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h1' : (2 : UInt32) ≤ src.size.toUInt32 := h1
    rw [UInt32.le_iff_toNat_le, hN] at h1'
    have h22 : (2 : UInt32).toNat = 2 := rfl
    refine ⟨rfl, by simp; omega, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj' with rfl | rfl
    · simp only [Nat.zero_add, List.getElem?_cons_zero, Option.some.injEq]
      exact (u8_of_u32 _ ENC_VERSION (by decide) h2).symm
    · simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
      exact (u8_of_u32 _ tag ht h3).symm
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd rfl h

theorem openAt_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (tag : UInt32) (ht : tag.toNat < 256)
    (h : At src 0 [1, tag.toUInt8]) : openAt src tag = 2 := by
  have hN := size_toUInt32 src hs
  have h0 := h.2 0 (by simp)
  have h1 := h.2 1 (by simp)
  simp only [Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1
  have hsz := h.1
  simp at hsz
  unfold openAt
  have c1 : decide (src.size.toUInt32 ≥ ENC_HEAD) = true := by
    apply decide_eq_true
    show (2 : UInt32) ≤ src.size.toUInt32
    rw [UInt32.le_iff_toNat_le, hN]; exact hsz
  have c2 : ((src.getD 0 0).toUInt32 == ENC_VERSION) = true := by rw [← h0]; rfl
  have c3 : ((src.getD 1 0).toUInt32 == tag) = true := by
    rw [← h1, beq_iff_eq]
    apply UInt32.toNat.inj
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]; omega
  simp only [c1, c2, c3, Bool.and_self, ↓reduceIte]; rfl

/-- What a header that read says about `src`: the canonical header bytes
are in place, the vector position follows them, and the two columns lie
inside `src`. -/
structure Head (src : Array UInt8) (h : DotsHead) : Prop where
  bytes : At src 0 (encHead h.actors.toNat h.cloud.toNat h.count.toNat)
  pos : h.at_.toNat = (encHead h.actors.toNat h.cloud.toNat h.count.toNat).length
  actors : h.actors.toNat ≤ 65536
  columns : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size
  count : h.count.toNat ≤ src.size

theorem ofNat_toUInt32 (v : UInt64) (h : v.toNat < 2 ^ 32) : UInt64.ofNat v.toUInt32.toNat = v := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_ofNat', UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (a := v.toNat) h]
  exact Nat.mod_eq_of_lt (by omega)

theorem At_pos {src : Array UInt8} {p q : Nat} {L : List UInt8} (h : At src p L) (hp : p = q) : At src q L :=
  hp ▸ h

/-- **A header that reads is canonical.** -/
theorem headAt_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (hat : (headAt src).at_ ≠ 0) :
    Head src (headAt src) := by
  unfold headAt at hat ⊢
  -- The third read succeeded, so each one before it did.
  have key : ∀ (A C M : VarintValue), M.next.toNat ≤ src.size ∨ M.next = 0 →
      (headOf src A C M).at_ ≠ 0 → M.next ≠ 0 := by
    intro A C M hM h
    intro hz
    unfold headOf at h
    simp [hz] at h
  have hMle : ∀ o, (getV src o).next.toNat ≤ src.size ∨ (getV src o).next = 0 := by
    intro o
    by_cases hz : (getV src o).next = 0
    · exact Or.inr hz
    · obtain ⟨_, a1, a2⟩ := getV_canon src hs o hz
      exact Or.inl (by have := a1.1; omega)
  have hM0 := key _ _ _ (hMle _) hat
  obtain ⟨c0, c1, c2⟩ := getV_canon src hs _ hM0
  obtain ⟨b0, b1, b2⟩ := getV_canon src hs _ c0
  obtain ⟨a0, a1, a2⟩ := getV_canon src hs _ b0
  obtain ⟨ho, hbytes⟩ := openAt_ne_zero src hs ENC_DOTS (by decide) a0
  have hMn : (getV src (getV src (getV src (openAt src ENC_DOTS)).next).next).next.toNat ≤ src.size := by
    have := c1.1; omega
  obtain ⟨heq, _, hA, hC, hM, hcol⟩ := headOf_spec src hs _ _ _ hat hMn
  rw [heq]
  rw [ho] at a1 a2
  have h22 : (2 : UInt32).toNat = 2 := rfl
  rw [h22] at a1 a2
  rw [ho] at hA hC hM hcol b1 b2 c1 c2 ⊢
  have eA := ofNat_toUInt32 (getV src 2).value (by omega)
  have eC := ofNat_toUInt32 (getV src (getV src 2).next).value (by omega)
  have eM := ofNat_toUInt32 (getV src (getV src (getV src 2).next).next).value (by omega)
  have hT : [1, ENC_DOTS.toUInt8] = ([1, 8] : List UInt8) := rfl
  rw [hT] at hbytes
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [encHead, eA, eC, eM]
    rw [At_append, At_append, At_append]
    refine ⟨⟨⟨hbytes, a1⟩, ?_⟩, ?_⟩
    · rw [a2] at b1
      exact At_pos b1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    · rw [b2, a2] at c1
      exact At_pos c1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  · simp only [encHead_length, eA, eC, eM]
    show (getV src (getV src (getV src 2).next).next).next.toNat = _
    omega
  · rw [UInt64.toNat_toUInt32]; exact Nat.le_trans (Nat.mod_le _ _) hA
  · show (getV src (getV src (getV src 2).next).next).next.toNat +
      8 * ((getV src 2).value.toUInt32.toNat + (getV src (getV src 2).next).value.toUInt32.toNat) ≤ src.size
    rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (a := (getV src 2).value.toNat) (by omega),
      Nat.mod_eq_of_lt (a := (getV src (getV src 2).next).value.toNat) (by omega)]
    exact hcol
  · show (getV src (getV src (getV src 2).next).next).value.toUInt32.toNat ≤ src.size
    rw [UInt64.toNat_toUInt32]; exact Nat.le_trans (Nat.mod_le _ _) hM

/-- **A canonical header reads.** -/
theorem headAt_at (src : Array UInt8) (hs : src.size < 2 ^ 32) (a c m : Nat) (ha : a ≤ 65536)
    (h : At src 0 (encHead a c m)) (hcol : (encHead a c m).length + 8 * (a + c) ≤ src.size)
    (hm : m ≤ src.size) :
    headAt src = ⟨a.toUInt32, c.toUInt32, m.toUInt32, (encHead a c m).length.toUInt32⟩ := by
  have hN := size_toUInt32 src hs
  have hsz : src.size.toUInt32.toUInt64.toNat = src.size := by rw [UInt32.toNat_toUInt64, hN]
  unfold encHead at h
  rw [At_append, At_append, At_append] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have hT : ([1, 8] : List UInt8) = [1, ENC_DOTS.toUInt8] := rfl
  have ho := openAt_at src hs ENC_DOTS (by decide) (hT ▸ h0)
  have h22 : (2 : UInt32).toNat = 2 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have hlen := encHead_length a c m
  have p1 := encV_pos (UInt64.ofNat a)
  have p2 := encV_pos (UInt64.ofNat c)
  have p3 := encV_pos (UInt64.ofNat m)
  obtain ⟨n1, g1, hn1⟩ := getV_at src hs 2 (by decide) (UInt64.ofNat a) (At_pos h1 (by simp [h22]))
  have hn1' : n1 ≠ 0 := fun hh => by rw [hh, h00] at hn1; omega
  obtain ⟨n2, g2, hn2⟩ := getV_at src hs n1 hn1' (UInt64.ofNat c) (At_pos h2 (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega))
  have hn2' : n2 ≠ 0 := fun hh => by rw [hh, h00] at hn2; omega
  obtain ⟨n3, g3, hn3⟩ := getV_at src hs n2 hn2' (UInt64.ofNat m) (At_pos h3 (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega))
  have hn3' : n3 ≠ 0 := fun hh => by rw [hh, h00] at hn3; omega
  have va : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have vc : (UInt64.ofNat c).toNat = c := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have vm : (UInt64.ofNat m).toNat = m := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlim : DOT_ACTOR_LIMIT.toUInt64.toNat = 65536 := rfl
  have h8 : DOTS_WORD.toUInt64.toNat = 8 := rfl
  have hn3v : n3.toNat = (encHead a c m).length := by rw [hlen]; omega
  unfold headAt
  rw [ho, g1]
  simp only
  rw [g2]
  simp only
  rw [g3]
  unfold headOf
  have c1 : (n3 != 0) = true := bne_iff_ne.mpr hn3'
  have c2 : decide (UInt64.ofNat a ≤ DOT_ACTOR_LIMIT.toUInt64) = true := by
    apply decide_eq_true; rw [UInt64.le_iff_toNat_le, va, hlim]; exact ha
  have c3 : decide (UInt64.ofNat c ≤ src.size.toUInt32.toUInt64) = true := by
    apply decide_eq_true; rw [UInt64.le_iff_toNat_le, vc, hsz]; omega
  have c4 : decide (UInt64.ofNat m ≤ src.size.toUInt32.toUInt64) = true := by
    apply decide_eq_true; rw [UInt64.le_iff_toNat_le, vm, hsz]; exact hm
  have c5 : decide (DOTS_WORD.toUInt64 * (UInt64.ofNat a + UInt64.ofNat c) ≤ (src.size.toUInt32 - n3).toUInt64) = true := by
    apply decide_eq_true
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mul, UInt64.toNat_add, h8, va, vc, UInt32.toNat_toUInt64,
      UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hN]; omega), hN]
    omega
  have e32 : ∀ n : Nat, n < 2 ^ 32 → (UInt64.ofNat n).toUInt32 = n.toUInt32 := by
    intro n hn
    apply UInt32.toNat.inj
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat', ofNat32_toNat _ hn, Nat.mod_eq_of_lt (a := n) (by omega)]
    exact Nat.mod_eq_of_lt hn
  simp only [c1, c2, c3, c4, c5, Bool.and_self, ↓reduceIte, e32 a (by omega), e32 c (by omega),
    e32 m (by omega)]
  congr 1
  apply UInt32.toNat.inj
  rw [hn3v, ofNat32_toNat _ (by omega)]

/-! ## The checks of `dots_scan` on the two columns are those of `dots_valid` -/

/-- The vector an encoding holds. -/
def vvOf (src : Array UInt8) (h : DotsHead) : Array UInt64 :=
  (wordsAt src h.at_.toNat h.actors.toNat).toArray

/-- The cloud an encoding holds. -/
def cloudOf (src : Array UInt8) (h : DotsHead) : Array UInt64 :=
  (wordsAt src (h.at_.toNat + 8 * h.actors.toNat) h.cloud.toNat).toArray

theorem vvOf_size (src : Array UInt8) (h : DotsHead) : (vvOf src h).size = h.actors.toNat := by
  simp [vvOf, wordsAt_length]

theorem cloudOf_size (src : Array UInt8) (h : DotsHead) : (cloudOf src h).size = h.cloud.toNat := by
  simp [cloudOf, wordsAt_length]

theorem toUInt32_toNat (x : UInt32) : x.toNat.toUInt32 = x := by
  apply UInt32.toNat.inj
  exact ofNat32_toNat _ x.toNat_lt

theorem vvOf_size32 (src : Array UInt8) (h : DotsHead) : (vvOf src h).size.toUInt32 = h.actors := by
  rw [vvOf_size, toUInt32_toNat]

theorem cloudOf_size32 (src : Array UInt8) (h : DotsHead) : (cloudOf src h).size.toUInt32 = h.cloud := by
  rw [cloudOf_size, toUInt32_toNat]

theorem word_vv (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (i : UInt32)
    (hi : i.toNat < h.actors.toNat) (fuel : Nat) (hf : 9 ≤ fuel) :
    enc_word src (h.at_ + DOTS_WORD * i) fuel = some ((vvOf src h).getD i.toNat 0) := by
  have hp := pos8 h.at_ i (by omega)
  rw [enc_word_eq src _ (by omega) fuel hf, hp, vvOf, wordsAt_getD src _ _ _ hi]

theorem word_cloud (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (i : UInt32)
    (hi : i.toNat < h.cloud.toNat) (fuel : Nat) (hf : 9 ≤ fuel) :
    enc_word src (h.at_ + DOTS_WORD * h.actors + DOTS_WORD * i) fuel =
      some ((cloudOf src h).getD i.toNat 0) := by
  have hb := pos8 h.at_ h.actors (by omega)
  have hp := pos8 (h.at_ + DOTS_WORD * h.actors) i (by omega)
  rw [enc_word_eq src _ (by omega) fuel hf, hp, hb, cloudOf, wordsAt_getD src _ _ _ hi]

theorem scan_loop1_of (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32) (r : Bool × UInt32), dots_valid.loop1 (vvOf src h) ok i fuel = some r →
    dots_scan.loop1 src h ok i (fuel + 9) = some r := by
  induction fuel with
  | zero => intro _ _ _ hr; simp [dots_valid.loop1] at hr
  | succ fuel ih =>
    intro ok i r hr
    unfold dots_valid.loop1 at hr
    rw [vvOf_size32] at hr
    show dots_scan.loop1 src h ok i (fuel + 9 + 1) = some r
    unfold dots_scan.loop1
    by_cases hc : (ok && decide (i < h.actors)) = true
    · simp only [hc, ↓reduceIte] at hr ⊢
      have hi : i.toNat < h.actors.toNat := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact UInt32.lt_iff_toNat_lt.mp hc.2
      rw [word_vv src h hs hcol i hi (fuel + 9) (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact ih _ _ _ hr
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact hr

theorem scan_loop2_of (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32) (below : UInt64) (r : Bool × UInt32),
    dots_valid.loop2 (vvOf src h) (cloudOf src h) ok i fuel = some r →
    (1 ≤ i.toNat → below = (cloudOf src h).getD (i.toNat - 1) 0) →
    ∃ b', dots_scan.loop2 src h (h.at_ + DOTS_WORD * h.actors) ok i below (fuel + 9) = some (r.1, r.2, b') := by
  induction fuel with
  | zero => intro _ _ _ _ hr; simp [dots_valid.loop2] at hr
  | succ fuel ih =>
    intro ok i below r hr hbelow
    unfold dots_valid.loop2 at hr
    rw [vvOf_size32, cloudOf_size32] at hr
    show ∃ b', dots_scan.loop2 src h _ ok i below (fuel + 9 + 1) = _
    unfold dots_scan.loop2
    by_cases hc : (ok && decide (i < h.cloud)) = true
    · have hi : i.toNat < h.cloud.toNat := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact UInt32.lt_iff_toNat_lt.mp hc.2
      simp only [hc, ↓reduceIte, MergeRefinement.dot_actor_eq, MergeRefinement.dot_seq_eq,
        Option.bind_eq_bind, Option.bind_some] at hr ⊢
      rw [word_cloud src h hs hcol i hi (fuel + 9) (by omega)]
      simp only [Option.bind_some]
      have hi1 := toNat_succ i (by have := h.cloud.toNat_lt; omega)
      have hor : ((i == 0) || decide (below < (cloudOf src h).getD i.toNat 0)) =
          ((i == 0) || decide ((cloudOf src h).getD (i - 1).toNat 0 < (cloudOf src h).getD i.toNat 0)) := by
        by_cases hz : i = 0
        · subst hz; rfl
        · have hpos : 1 ≤ i.toNat := by
            apply Nat.pos_of_ne_zero
            intro h0; exact hz (UInt32.toNat.inj h0)
          rw [hbelow hpos, toNat_pred i hpos]
      rw [hor]
      by_cases hok1 : (decide (dotActor ((cloudOf src h).getD i.toNat 0) < h.actors) &&
          ((i == 0) || decide ((cloudOf src h).getD (i - 1).toNat 0 < (cloudOf src h).getD i.toNat 0))) = true
      · have ha : (dotActor ((cloudOf src h).getD i.toNat 0)).toNat < h.actors.toNat := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
          exact UInt32.lt_iff_toNat_lt.mp hok1.1
        simp only [hok1, ↓reduceIte, Bool.true_and, word_vv src h hs hcol _ ha (fuel + 9) (by omega),
          Option.bind_some, Option.pure_def] at hr ⊢
        exact ih _ _ _ _ hr (fun _ => by rw [hi1, Nat.add_sub_cancel])
      · simp only [hok1, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.bind_some, Option.pure_def] at hr ⊢
        exact ih _ _ _ _ hr (fun _ => by rw [hi1, Nat.add_sub_cancel])
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq] at hr ⊢
      exact ⟨below, by rw [← hr]⟩

theorem seen_loop_of (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (dot : UInt64) (fuel : Nat) :
    ∀ (lo hi : UInt32) (r : UInt32 × UInt32), gset_lower.loop1 (cloudOf src h) dot lo hi fuel = some r →
    hi.toNat ≤ h.cloud.toNat →
    dots_seen.loop1 src dot (h.at_ + DOTS_WORD * h.actors) lo hi (fuel + 9) = some r := by
  induction fuel with
  | zero => intro _ _ _ hr; simp [gset_lower.loop1] at hr
  | succ fuel ih =>
    intro lo hi r hr hhi
    unfold gset_lower.loop1 at hr
    show dots_seen.loop1 src dot _ lo hi (fuel + 9 + 1) = some r
    unfold dots_seen.loop1
    by_cases hc : lo < hi
    · have hlt : lo.toNat < hi.toNat := UInt32.lt_iff_toNat_lt.mp hc
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega),
          show (2 : UInt32).toNat = 2 from rfl]
        exact Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)
      simp only [hc, decide_true, ↓reduceIte, Option.bind_eq_bind] at hr ⊢
      rw [word_cloud src h hs hcol _ (by rw [hmid]; omega) (fuel + 9) (by omega)]
      simp only [Option.bind_some]
      by_cases hk : (cloudOf src h).getD (lo + (hi - lo) / 2).toNat 0 < dot
      · simp only [hk, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some] at hr ⊢
        exact ih _ _ _ hr hhi
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some] at hr ⊢
        exact ih _ _ _ hr (by rw [hmid]; omega)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact hr

/-- **`dots_seen` decides the context of the encoding**: for a dot whose
actor is one of the encoding's, over a strictly increasing encoded cloud, it
is `ctxHas` on the vector and the cloud the encoding holds. -/
theorem dots_seen_spec (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size)
    (hsorted : (cloudOf src h).toList.Pairwise (· < ·)) (dot : UInt64)
    (ha : (dotActor dot).toNat < h.actors.toNat) (fuel : Nat) (hf : h.cloud.toNat + 10 < fuel) :
    dots_seen src h dot fuel = some (decide (ctxHas (vvOf src h) (cloudOf src h).toList dot)) := by
  have hcs := cloudOf_size src h
  have hcl : (cloudOf src h).size < 2 ^ 32 := by rw [hcs]; exact h.cloud.toNat_lt
  unfold dots_seen
  simp only [MergeRefinement.dot_seq_eq, MergeRefinement.dot_actor_eq, word_vv src h hs hcol _ ha fuel (by omega),
    Option.bind_eq_bind, Option.bind_some]
  by_cases hcov : dotSeq dot ≤ (vvOf src h).getD (dotActor dot).toNat 0
  · have hctx : ctxHas (vvOf src h) (cloudOf src h).toList dot := Or.inl ⟨by rw [vvOf_size]; exact ha, hcov⟩
    simp only [hcov, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some, decide_eq_true hctx]
  · have hiff : decide (ctxHas (vvOf src h) (cloudOf src h).toList dot) = decide (dot ∈ (cloudOf src h).toList) :=
      decide_eq_decide.mpr ⟨fun hh => hh.resolve_left (fun x => hcov x.2), Or.inr⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 9 := ⟨fuel - 9, by omega⟩
    have hC := gset_contains_spec (cloudOf src h) hcl hsorted dot f (by omega)
    obtain ⟨lo', hi', heq, hlo, _, _⟩ := gset_lower_loop (cloudOf src h) hcl hsorted dot f 0
      (cloudOf src h).size.toUInt32 (by simp) (by rw [size_toUInt32 _ hcl]; exact Nat.le_refl _) (by simp)
      (by intro p hp hps; rw [size_toUInt32 _ hcl] at hp; omega) (by rw [size_toUInt32 _ hcl]; simp; omega)
    unfold gset_contains gset_lower at hC
    simp only [heq, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hC
    rw [cloudOf_size32] at heq hC
    have hseen := seen_loop_of src h hs hcol dot f 0 h.cloud (lo', hi') heq (Nat.le_refl _)
    simp only [hcov, decide_false, Bool.false_eq_true, ↓reduceIte, hseen, Option.bind_some, Option.pure_def]
    rw [hiff, ← hC]
    by_cases hlt : lo' < h.cloud
    · simp only [hlt, decide_true, ↓reduceIte, Bool.true_and,
        word_cloud src h hs hcol lo' (UInt32.lt_iff_toNat_lt.mp hlt) (f + 9) (by omega), Option.bind_some]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

/-! ## The entries: what the third loop of `dots_scan` checks -/

/-- What the third loop of `dots_scan` checks over `n` entries read from
`at_` on, with `key` and `last` the key and the dot of the entry before
(`first`: there is none). Every read succeeds; the key difference does not
carry the key past `2^64 - 1`; the actor is one of the encoding's and the
sequence number is within `1 … 2^48 - 1`; the entry is above the one before
it; and its dot is in the encoded context. -/
def Scan3 (src : Array UInt8) (h : DotsHead) : Bool → UInt64 → UInt64 → UInt32 → Nat → Prop
  | _, _, _, _, 0 => True
  | first, key, last, at_, n + 1 =>
    (itemAt src at_).next ≠ 0 ∧ (itemAt src at_).key ≤ U64_MAX - key ∧
    (itemAt src at_).actor < h.actors.toUInt64 ∧ (itemAt src at_).seq ≠ 0 ∧
    (itemAt src at_).seq ≤ DOT_SEQ_MAX ∧
    (first = true ∨ (itemAt src at_).key ≠ 0 ∨ last < (entryOf (itemAt src at_)).dot) ∧
    ctxHas (vvOf src h) (cloudOf src h).toList (entryOf (itemAt src at_)).dot ∧
    Scan3 src h false (key + (itemAt src at_).key) (entryOf (itemAt src at_)).dot (itemAt src at_).next n

theorem dot_pack_item (it : SyncItem) (fuel : Nat) :
    dot_pack it.actor.toUInt32 it.seq fuel = some (entryOf it).dot := rfl

theorem item_actor (h : DotsHead) (ha : h.actors.toNat ≤ 65536) (it : SyncItem)
    (hlt : it.actor < h.actors.toUInt64) :
    it.actor.toNat < 65536 ∧ (dotActor (entryOf it).dot).toNat < h.actors.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64] at hlt
  have h1 : it.actor.toNat < 65536 := by omega
  have h2 := actorOf_entryOf it h1
  have h3 : (dotActor (entryOf it).dot).toUInt64.toNat = it.actor.toNat := congrArg UInt64.toNat h2
  rw [UInt32.toNat_toUInt64] at h3
  exact ⟨h1, by omega⟩

/-- **The third loop of `dots_scan`.** It returns for every input, and it
ends accepting at a position that is not zero exactly when `Scan3` holds
of the entries left; the position is then the one after them. -/
theorem scan_loop3 (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (ha : h.actors.toNat ≤ 65536)
    (fuel : Nat) :
    ∀ (ok : Bool) (i at_ : UInt32) (key last : UInt64),
    (ok = true → (cloudOf src h).toList.Pairwise (· < ·)) → i.toNat ≤ h.count.toNat →
    (h.count.toNat - i.toNat) + h.cloud.toNat + 12 < fuel →
    ∃ ok' i' at' key' last', dots_scan.loop3 src h ok i at_ key last fuel = some (ok', i', at', key', last') ∧
      ((ok' = true ∧ at' ≠ 0) ↔
        (ok = true ∧ at_ ≠ 0 ∧ Scan3 src h (i == 0) key last at_ (h.count.toNat - i.toNat))) ∧
      (ok' = true → at' ≠ 0 → at' = posAfter src at_ (h.count.toNat - i.toNat)) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro ok i at_ key last hsorted hi hf
    unfold dots_scan.loop3
    by_cases hc : ((ok && (at_ != 0)) && decide (i < h.count)) = true
    · have hc' := hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc'
      obtain ⟨⟨hok, hat⟩, hlt⟩ := hc'
      have hlt' : i.toNat < h.count.toNat := UInt32.lt_iff_toNat_lt.mp hlt
      obtain ⟨m, hm⟩ : ∃ m, h.count.toNat - i.toNat = m + 1 := ⟨h.count.toNat - i.toNat - 1, by omega⟩
      have hi1 := toNat_succ i (by have := h.count.toNat_lt; omega)
      have hm' : h.count.toNat - (i + 1).toNat = m := by rw [hi1]; omega
      have hnz : ((i + 1) == (0 : UInt32)) = false := by
        apply beq_false_of_ne
        intro hz
        have := congrArg UInt32.toNat hz
        rw [hi1] at this
        exact absurd this (by show i.toNat + 1 ≠ 0; omega)
      simp only [hc, ↓reduceIte, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some]
      have e1 : (getV src at_).value = (itemAt src at_).key := rfl
      have e2 : (getV src (getV src at_).next).value = (itemAt src at_).actor := rfl
      have e3 : (getV src (getV src (getV src at_).next).next).value = (itemAt src at_).seq := rfl
      have e4 : (getV src (getV src (getV src at_).next).next).next = (itemAt src at_).next := rfl
      rw [e3, e4, e2, e1, hm]
      -- The step, given what the rest of the loop does from the new state.
      have step : ∀ (ok2 : Bool) (key2 last2 : UInt64),
          (ok2 = true → (itemAt src at_).next ≠ 0 →
            Scan3 src h false key2 last2 (itemAt src at_).next m →
            Scan3 src h (i == 0) key last at_ (m + 1)) →
          (Scan3 src h (i == 0) key last at_ (m + 1) →
            ok2 = true ∧ key2 = key + (itemAt src at_).key ∧ last2 = (entryOf (itemAt src at_)).dot) →
          ∃ ok' i' at' key' last', dots_scan.loop3 src h ok2 (i + 1) (itemAt src at_).next key2 last2 fuel =
              some (ok', i', at', key', last') ∧
            ((ok' = true ∧ at' ≠ 0) ↔ (ok = true ∧ at_ ≠ 0 ∧ Scan3 src h (i == 0) key last at_ (m + 1))) ∧
            (ok' = true → at' ≠ 0 → at' = posAfter src at_ (m + 1)) := by
        intro ok2 key2 last2 hback hfwd
        obtain ⟨ok', i', at', key', last', heq, hiff, hpos⟩ := ih ok2 (i + 1) (itemAt src at_).next key2 last2
          (fun _ => hsorted hok) (by omega) (by omega)
        rw [hm', hnz] at hiff
        rw [hm'] at hpos
        refine ⟨ok', i', at', key', last', heq, ?_, fun h1 h2 => by rw [posAfter_succ]; exact hpos h1 h2⟩
        rw [hiff]
        constructor
        · rintro ⟨a, b, c⟩
          exact ⟨hok, hat, hback a b c⟩
        · rintro ⟨_, _, c⟩
          obtain ⟨a, rfl, rfl⟩ := hfwd c
          exact ⟨a, c.1, c.2.2.2.2.2.2.2⟩
      by_cases hchk : (((decide ((itemAt src at_).key ≤ U64_MAX - key) &&
          decide ((itemAt src at_).actor < h.actors.toUInt64)) && ((itemAt src at_).seq != 0)) &&
          decide ((itemAt src at_).seq ≤ DOT_SEQ_MAX)) = true
      · have hchk' := hchk
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk'
        obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hchk'
        obtain ⟨_, hact⟩ := item_actor h ha (itemAt src at_) k2
        simp only [hchk, ↓reduceIte, dot_pack_item, Option.bind_some]
        by_cases hord : (((i == 0) || ((itemAt src at_).key != 0)) ||
            decide (last < (entryOf (itemAt src at_)).dot)) = true
        · simp only [hord, ↓reduceIte, dots_seen_spec src h hs hcol (hsorted hok) _ hact fuel (by omega),
            Option.bind_some, Option.pure_def]
          apply step
          · intro a b c
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hord
            have hord' : (i == 0) = true ∨ (itemAt src at_).key ≠ 0 ∨ last < (entryOf (itemAt src at_)).dot := by
              rcases hord with (h1 | h1) | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr h1)
            exact ⟨b, k1, k2, k3, k4, hord', of_decide_eq_true a, c⟩
          · intro c
            exact ⟨decide_eq_true c.2.2.2.2.2.2.1, rfl, rfl⟩
        · simp only [hord, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.pure_def]
          apply step
          · intro a; exact absurd a (by decide)
          · intro c
            exfalso
            apply hord
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
            rcases c.2.2.2.2.2.1 with h1 | h1 | h1
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h1
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.pure_def]
        apply step
        · intro a; exact absurd a (by decide)
        · intro c
          exfalso
          apply hchk
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨⟨⟨c.2.1, c.2.2.1⟩, c.2.2.2.1⟩, c.2.2.2.2.1⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      refine ⟨ok, i, at_, key, last, rfl, ?_, ?_⟩
      · constructor
        · rintro ⟨a, b⟩
          have hz : h.count.toNat - i.toNat = 0 := by
            have : ¬ i < h.count := by
              intro hlt
              apply hc
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
              exact ⟨⟨a, b⟩, hlt⟩
            rw [UInt32.lt_iff_toNat_lt] at this; omega
          rw [hz]
          exact ⟨a, b, trivial⟩
        · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
      · intro a b
        have hz : h.count.toNat - i.toNat = 0 := by
          have : ¬ i < h.count := by
            intro hlt
            apply hc
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
            exact ⟨⟨a, b⟩, hlt⟩
          rw [UInt32.lt_iff_toNat_lt] at this; omega
        rw [hz]; rfl

/-! ## What `Scan3` says about the bytes and about the entries -/

/-- **Accepted entries are canonical.** The entries `Scan3` holds of are in
place as their encodings, one after the other. -/
theorem scan3_canon (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32) (ha : h.actors.toNat ≤ 65536)
    (n : Nat) : ∀ (first : Bool) (key last : UInt64) (at_ : UInt32), at_.toNat ≤ src.size →
    Scan3 src h first key last at_ n →
    At src at_.toNat ((entriesAt src at_ n).flatMap encEntry) ∧
      (posAfter src at_ n).toNat = at_.toNat + ((entriesAt src at_ n).flatMap encEntry).length := by
  induction n with
  | zero => intro _ _ _ at_ hle _; exact ⟨At_nil src _ hle, rfl⟩
  | succ n ih =>
    intro first key last at_ hle hsc
    obtain ⟨hnx, _, hact, _, hsq, _, _, hrest⟩ := hsc
    obtain ⟨ha', _⟩ := item_actor h ha _ hact
    obtain ⟨_, c1, c2⟩ := item_canon src hs at_ hnx ha' hsq
    obtain ⟨i1, i2⟩ := ih _ _ _ _ (by have := c1.1; omega) hrest
    simp only [entriesAt_succ, posAfter_succ, List.flatMap_cons, List.length_append]
    refine ⟨(At_append _ _ _ _).mpr ⟨c1, by rw [← c2]; exact i1⟩, by rw [i2]; omega⟩

/-- Every accepted entry has a real dot of an actor of the vector, inside
the encoded context. -/
theorem scan3_observed (src : Array UInt8) (h : DotsHead) (ha : h.actors.toNat ≤ 65536) (n : Nat) :
    ∀ (first : Bool) (key last : UInt64) (at_ : UInt32), Scan3 src h first key last at_ n →
    ∀ e, e ∈ sums key (entriesAt src at_ n) → dotSeq e.dot ≠ 0 ∧ (dotActor e.dot).toNat < h.actors.toNat ∧
      ctxHas (vvOf src h) (cloudOf src h).toList e.dot := by
  induction n with
  | zero => intro _ _ _ _ _ e he; simp [entriesAt, sums] at he
  | succ n ih =>
    intro first key last at_ hsc e he
    obtain ⟨_, _, hact, hs0, hsq, _, hctx, hrest⟩ := hsc
    simp only [entriesAt_succ, sums, List.mem_cons] at he
    rcases he with rfl | he
    · obtain ⟨_, hact'⟩ := item_actor h ha _ hact
      refine ⟨?_, hact', hctx⟩
      show dseq (entryOf (itemAt src at_)).dot ≠ 0
      rw [dseq_entryOf _ hsq]; exact hs0
    · exact ih _ _ _ _ hrest e he

theorem less_step (key d last dot : UInt64) (hd : d ≤ U64_MAX - key) (hor : d ≠ 0 ∨ last < dot) :
    dottedLess ⟨key, last⟩ ⟨key + d, dot⟩ = true := by
  have hM : U64_MAX.toNat = 2 ^ 64 - 1 := rfl
  have hk := key.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hM]; omega), hM] at hd
  have hsum : (key + d).toNat = key.toNat + d.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  unfold dottedLess
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  by_cases hz : d = 0
  · subst hz
    right
    exact ⟨by simp, hor.resolve_left (fun hh => hh rfl)⟩
  · left
    rw [UInt64.lt_iff_toNat_lt, hsum]
    have : d.toNat ≠ 0 := fun hh => hz (UInt64.toNat.inj hh)
    omega

theorem sorted_cons (x y : Dotted) (l : List Dotted) (hxy : dottedLess x y = true)
    (hs : EntriesSorted (y :: l)) : EntriesSorted (x :: y :: l) := by
  unfold EntriesSorted at hs ⊢
  have hs' := hs
  rw [List.pairwise_cons] at hs ⊢
  refine ⟨fun z hz => ?_, hs'⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxy
  · exact dottedLess_trans _ _ _ hxy (hs.1 z hz)

/-- The accepted entries after an entry `(key, last)` increase strictly
from it. -/
theorem scan3_sorted_from (src : Array UInt8) (h : DotsHead) (n : Nat) :
    ∀ (key last : UInt64) (at_ : UInt32), Scan3 src h false key last at_ n →
    EntriesSorted (⟨key, last⟩ :: sums key (entriesAt src at_ n)) := by
  induction n with
  | zero => intro _ _ _ _; simp [entriesAt, sums, EntriesSorted]
  | succ n ih =>
    intro key last at_ hsc
    obtain ⟨_, hd, _, _, _, hor, _, hrest⟩ := hsc
    simp only [entriesAt_succ, sums]
    apply sorted_cons _ _ _ _ (ih _ _ _ hrest)
    exact less_step key _ last _ hd (hor.resolve_left (by decide))

/-- The accepted entries increase strictly by `(key, dot)`. -/
theorem scan3_sorted (src : Array UInt8) (h : DotsHead) (n : Nat) (first : Bool) (key last : UInt64)
    (at_ : UInt32) (hsc : Scan3 src h first key last at_ n) :
    EntriesSorted (sums key (entriesAt src at_ n)) := by
  cases n with
  | zero => simp [entriesAt, sums, EntriesSorted]
  | succ n =>
    obtain ⟨_, _, _, _, _, _, _, hrest⟩ := hsc
    simp only [entriesAt_succ, sums]
    exact scan3_sorted_from src h n _ _ _ hrest

/-- **Encoded entries of a checked state pass the third loop.** -/
theorem scan3_of (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32) :
    ∀ (es : List Dotted) (first : Bool) (key last : UInt64) (at_ : UInt32), at_ ≠ 0 →
    At src at_.toNat ((gaps key es).flatMap encEntry) →
    (∀ e, es.head? = some e → key ≤ e.key ∧ (first = true ∨ e.key - key ≠ 0 ∨ last < e.dot)) →
    (∀ e, e ∈ es → dotSeq e.dot ≠ 0 ∧ (dotActor e.dot).toNat < h.actors.toNat ∧
      ctxHas (vvOf src h) (cloudOf src h).toList e.dot) →
    EntriesSorted es → Scan3 src h first key last at_ es.length := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ _ _ _; trivial
  | cons e es ih =>
    intro first key last at_ hat hAt hlead hobs hsorted
    simp only [gaps, List.flatMap_cons] at hAt
    rw [At_append] at hAt
    obtain ⟨nx, hit, hnx⟩ := itemAt_at src hs at_ hat ⟨e.key - key, e.dot⟩ hAt.1
    have hpe := encEntry_pos (⟨e.key - key, e.dot⟩ : Dotted)
    have h00 : (0 : UInt32).toNat = 0 := rfl
    have hnx' : nx ≠ 0 := fun hh => by rw [hh, h00] at hnx; omega
    obtain ⟨hk, hord⟩ := hlead e rfl
    obtain ⟨o1, o2, o3⟩ := hobs e (List.mem_cons_self)
    have hM : U64_MAX.toNat = 2 ^ 64 - 1 := rfl
    have hback : key + (e.key - key) = e.key := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
    show (itemAt src at_).next ≠ 0 ∧ (itemAt src at_).key ≤ U64_MAX - key ∧
      (itemAt src at_).actor < h.actors.toUInt64 ∧ (itemAt src at_).seq ≠ 0 ∧
      (itemAt src at_).seq ≤ DOT_SEQ_MAX ∧
      (first = true ∨ (itemAt src at_).key ≠ 0 ∨ last < (entryOf (itemAt src at_)).dot) ∧
      ctxHas (vvOf src h) (cloudOf src h).toList (entryOf (itemAt src at_)).dot ∧
      Scan3 src h false (key + (itemAt src at_).key) (entryOf (itemAt src at_)).dot (itemAt src at_).next
        es.length
    rw [hit, entryOf_fields (⟨e.key - key, e.dot⟩ : Dotted) nx]
    simp only [hback]
    refine ⟨hnx', ?_, ?_, o1, ?_, hord, o3, ?_⟩
    · have := e.key.toNat_lt
      rw [UInt64.le_iff_toNat_le] at hk ⊢
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hk),
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hM]; have := key.toNat_lt; omega), hM]
      omega
    · show (dotActor e.dot).toUInt64 < h.actors.toUInt64
      rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]; exact o2
    · show dseq e.dot ≤ DOT_SEQ_MAX
      rw [UInt64.le_iff_toNat_le, dseq_toNat]
      have : DOT_SEQ_MAX.toNat = 2 ^ 48 - 1 := rfl
      rw [this]
      have := Nat.mod_lt e.dot.toNat (show 0 < 2 ^ 48 by omega)
      omega
    · unfold EntriesSorted at hsorted
      rw [List.pairwise_cons] at hsorted
      apply ih false e.key e.dot nx hnx' (by rw [hnx]; exact hAt.2) ?_ (fun x hx => hobs x (List.mem_cons_of_mem _ hx))
        hsorted.2
      intro e2 he2
      have hmem : e2 ∈ es := List.mem_of_mem_head? he2
      have hless := hsorted.1 e2 hmem
      rw [dottedLess_iff] at hless
      refine ⟨by rw [UInt64.le_iff_toNat_le]; omega, Or.inr ?_⟩
      rcases hless with hl | ⟨hl1, hl2⟩
      · left
        intro hz
        have := congrArg UInt64.toNat hz
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)] at this
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
      · right; rw [UInt64.lt_iff_toNat_lt]; exact hl2

/-! ## Storing: `dots_fill` -/

/-- An array whose first `l.length` positions were overwritten with `l`. -/
theorem prefix_toList {α : Type} (xs xs' : Array α) (d : α) (l : List α) (f : Nat → α)
    (hsz : xs'.size = xs.size) (hl : l.length ≤ xs.size) (hf : ∀ k, k < l.length → l[k]? = some (f k))
    (h : ∀ k, xs'.getD k d = if k < l.length then f k else xs.getD k d) :
    xs'.toList = l ++ xs.toList.drop l.length := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < xs.size
  · rw [toList_getElem? xs' d k (by omega), h k]
    by_cases hkl : k < l.length
    · rw [if_pos hkl, List.getElem?_append_left hkl, hf k hkl]
    · rw [if_neg hkl, List.getElem?_append_right (by omega), List.getElem?_drop,
        show l.length + (k - l.length) = k by omega, toList_getElem? xs d k hk]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem fill_loop1 (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (fuel : Nat) :
    ∀ (vv : Array UInt64) (i : UInt32), (h.actors.toNat - i.toNat) + 9 < fuel →
    ∃ vv' i', dots_fill.loop1 vv src h i fuel = some (vv', i') ∧ vv'.size = vv.size ∧
      ∀ k, vv'.getD k 0 = if i.toNat ≤ k ∧ k < h.actors.toNat ∧ k < vv.size
        then (vvOf src h).getD k 0 else vv.getD k 0 := by
  induction fuel with
  | zero => intro _ _ hf; omega
  | succ fuel ih =>
    intro vv i hf
    unfold dots_fill.loop1
    by_cases hc : i < h.actors
    · have hlt : i.toNat < h.actors.toNat := UInt32.lt_iff_toNat_lt.mp hc
      have hi1 := toNat_succ i (by have := h.actors.toNat_lt; omega)
      simp only [hc, decide_true, ↓reduceIte, word_vv src h hs hcol i hlt fuel (by omega), Option.bind_eq_bind,
        Option.bind_some]
      obtain ⟨vv', i', heq, hsz, hread⟩ := ih (vv.setIfInBounds i.toNat ((vvOf src h).getD i.toNat 0)) (i + 1)
        (by omega)
      refine ⟨vv', i', heq, by rw [hsz, Array.size_setIfInBounds], fun k => ?_⟩
      rw [hread k, getD_set, Array.size_setIfInBounds, hi1]
      by_cases hk : i.toNat + 1 ≤ k ∧ k < h.actors.toNat ∧ k < vv.size
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk]
        by_cases hki : i.toNat = k ∧ i.toNat < vv.size
        · rw [if_pos hki, if_pos (by omega), hki.1]
        · rw [if_neg hki, if_neg (by omega)]
    · have hge : ¬ i.toNat < h.actors.toNat := fun hh => hc (UInt32.lt_iff_toNat_lt.mpr hh)
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨vv, i, rfl, rfl, fun k => by rw [if_neg (by omega)]⟩

theorem fill_loop2 (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size) (fuel : Nat) :
    ∀ (cloud : Array UInt64) (i : UInt32), (h.cloud.toNat - i.toNat) + 9 < fuel →
    ∃ cloud' i', dots_fill.loop2 cloud src h (h.at_ + DOTS_WORD * h.actors) i fuel = some (cloud', i') ∧
      cloud'.size = cloud.size ∧
      ∀ k, cloud'.getD k 0 = if i.toNat ≤ k ∧ k < h.cloud.toNat ∧ k < cloud.size
        then (cloudOf src h).getD k 0 else cloud.getD k 0 := by
  induction fuel with
  | zero => intro _ _ hf; omega
  | succ fuel ih =>
    intro cloud i hf
    unfold dots_fill.loop2
    by_cases hc : i < h.cloud
    · have hlt : i.toNat < h.cloud.toNat := UInt32.lt_iff_toNat_lt.mp hc
      have hi1 := toNat_succ i (by have := h.cloud.toNat_lt; omega)
      simp only [hc, decide_true, ↓reduceIte, word_cloud src h hs hcol i hlt fuel (by omega), Option.bind_eq_bind,
        Option.bind_some]
      obtain ⟨cloud', i', heq, hsz, hread⟩ :=
        ih (cloud.setIfInBounds i.toNat ((cloudOf src h).getD i.toNat 0)) (i + 1) (by omega)
      refine ⟨cloud', i', heq, by rw [hsz, Array.size_setIfInBounds], fun k => ?_⟩
      rw [hread k, getD_set, Array.size_setIfInBounds, hi1]
      by_cases hk : i.toNat + 1 ≤ k ∧ k < h.cloud.toNat ∧ k < cloud.size
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk]
        by_cases hki : i.toNat = k ∧ i.toNat < cloud.size
        · rw [if_pos hki, if_pos (by omega), hki.1]
        · rw [if_neg hki, if_neg (by omega)]
    · have hge : ¬ i.toNat < h.cloud.toNat := fun hh => hc (UInt32.lt_iff_toNat_lt.mpr hh)
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨cloud, i, rfl, rfl, fun k => by rw [if_neg (by omega)]⟩

theorem fill_loop3 (src : Array UInt8) (h : DotsHead) (fuel : Nat) :
    ∀ (entries : Array Dotted) (i at_ : UInt32) (key : UInt64), i.toNat ≤ h.count.toNat →
    (h.count.toNat - i.toNat) + 11 < fuel →
    ∃ entries' i' at' key', dots_fill.loop3 entries src h i at_ key fuel = some (entries', i', at', key') ∧
      entries'.size = entries.size ∧
      ∀ k, entries'.getD k default = if i.toNat ≤ k ∧ k < h.count.toNat ∧ k < entries.size
        then (sums key (entriesAt src at_ (h.count.toNat - i.toNat))).getD (k - i.toNat) default
        else entries.getD k default := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro entries i at_ key hi hf
    unfold dots_fill.loop3
    by_cases hc : i < h.count
    · have hlt : i.toNat < h.count.toNat := UInt32.lt_iff_toNat_lt.mp hc
      have hi1 := toNat_succ i (by have := h.count.toNat_lt; omega)
      obtain ⟨m, hm⟩ : ∃ m, h.count.toNat - i.toNat = m + 1 := ⟨h.count.toNat - i.toNat - 1, by omega⟩
      have hm' : h.count.toNat - (i + 1).toNat = m := by rw [hi1]; omega
      simp only [hc, decide_true, ↓reduceIte, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind,
        Option.bind_some]
      have e1 : (getV src at_).value = (itemAt src at_).key := rfl
      have e2 : (getV src (getV src at_).next).value = (itemAt src at_).actor := rfl
      have e3 : (getV src (getV src (getV src at_).next).next).value = (itemAt src at_).seq := rfl
      have e4 : (getV src (getV src (getV src at_).next).next).next = (itemAt src at_).next := rfl
      rw [e3, e4, e2, e1]
      simp only [dot_pack_item, Option.bind_some]
      obtain ⟨entries', i', at', key', heq, hsz, hread⟩ := ih
        (entries.setIfInBounds i.toNat ⟨key + (itemAt src at_).key, (entryOf (itemAt src at_)).dot⟩) (i + 1)
        (itemAt src at_).next (key + (itemAt src at_).key) (by omega) (by omega)
      refine ⟨entries', i', at', key', heq, by rw [hsz, Array.size_setIfInBounds], fun k => ?_⟩
      rw [hread k, getD_set, Array.size_setIfInBounds, hm', hi1, hm, entriesAt_succ]
      have hk0 : (entryOf (itemAt src at_)).key = (itemAt src at_).key := rfl
      simp only [sums, hk0]
      by_cases hk : i.toNat + 1 ≤ k ∧ k < h.count.toNat ∧ k < entries.size
      · rw [if_pos hk, if_pos (by omega), show k - i.toNat = (k - (i.toNat + 1)) + 1 by omega,
          List.getD_cons_succ]
      · rw [if_neg hk]
        by_cases hki : i.toNat = k ∧ i.toNat < entries.size
        · rw [if_pos hki, if_pos (by omega), ← hki.1, Nat.sub_self, List.getD_cons_zero]
        · rw [if_neg hki, if_neg (by omega)]
    · have hge : ¬ i.toNat < h.count.toNat := fun hh => hc (UInt32.lt_iff_toNat_lt.mpr hh)
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨entries, i, at_, key, rfl, rfl, fun k => by rw [if_neg (by omega)]⟩

/-- The position of the first entry. -/
def entsPos (h : DotsHead) : UInt32 := h.at_ + DOTS_WORD * h.actors + DOTS_WORD * h.cloud

/-- The entries an encoding holds. -/
def entsOf (src : Array UInt8) (h : DotsHead) : List Dotted :=
  sums 0 (entriesAt src (entsPos h) h.count.toNat)

theorem entsOf_length (src : Array UInt8) (h : DotsHead) : (entsOf src h).length = h.count.toNat := by
  rw [entsOf, sums_length, entriesAt_length]

theorem list_getD_some {α : Type} (l : List α) (d : α) (k : Nat) (hk : k < l.length) :
    l[k]? = some (l.getD k d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

/-- **What `dots_fill` stores.** For a header whose columns lie inside
`src` and storage that holds the three counts, the first positions of each
array become what the encoding holds and the rest is left as it was. -/
theorem dots_fill_spec (src : Array UInt8) (h : DotsHead) (hs : src.size < 2 ^ 32)
    (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) ≤ src.size)
    (entries : Array Dotted) (vv cloud : Array UInt64) (he : h.count.toNat ≤ entries.size)
    (hv : h.actors.toNat ≤ vv.size) (hcl : h.cloud.toNat ≤ cloud.size) (fuel : Nat)
    (hf : h.actors.toNat + h.cloud.toNat + h.count.toNat + 12 ≤ fuel) :
    ∃ entries' vv' cloud', dots_fill entries vv cloud src h fuel = some ((), entries', vv', cloud') ∧
      entries'.toList = entsOf src h ++ entries.toList.drop h.count.toNat ∧
      vv'.toList = (vvOf src h).toList ++ vv.toList.drop h.actors.toNat ∧
      cloud'.toList = (cloudOf src h).toList ++ cloud.toList.drop h.cloud.toNat := by
  have h00 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨vv', i1, e1, s1, r1⟩ := fill_loop1 src h hs hcol fuel vv 0 (by rw [h00]; omega)
  obtain ⟨cloud', i2, e2, s2, r2⟩ := fill_loop2 src h hs hcol fuel cloud 0 (by rw [h00]; omega)
  obtain ⟨entries', i3, at3, k3, e3, s3, r3⟩ := fill_loop3 src h fuel entries 0 (entsPos h) 0 (by simp)
    (by rw [h00]; omega)
  unfold dots_fill
  simp only [e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have e3' : dots_fill.loop3 entries src h 0 (h.at_ + DOTS_WORD * h.actors + DOTS_WORD * h.cloud) 0 fuel =
      some (entries', i3, at3, k3) := e3
  simp only [e3', Option.bind_some]
  refine ⟨entries', vv', cloud', rfl, ?_, ?_, ?_⟩
  · have hl := entsOf_length src h
    rw [← hl]
    apply prefix_toList entries entries' default (entsOf src h) (fun k => (entsOf src h).getD k default) s3
      (by omega) (fun k hk => list_getD_some _ _ k hk)
    intro k
    rw [r3 k, h00, hl]
    by_cases hk : k < h.count.toNat
    · rw [if_pos (by omega), if_pos hk]; rfl
    · rw [if_neg (by omega), if_neg hk]
  · have hl : (vvOf src h).toList.length = h.actors.toNat := by rw [Array.length_toList, vvOf_size]
    rw [← hl]
    apply prefix_toList vv vv' 0 (vvOf src h).toList (fun k => (vvOf src h).getD k 0) s1 (by omega)
      (fun k hk => toList_getElem? _ 0 k (by simpa using hk))
    intro k
    rw [r1 k, h00, hl]
    by_cases hk : k < h.actors.toNat
    · rw [if_pos (by omega), if_pos hk]
    · rw [if_neg (by omega), if_neg hk]
  · have hl : (cloudOf src h).toList.length = h.cloud.toNat := by rw [Array.length_toList, cloudOf_size]
    rw [← hl]
    apply prefix_toList cloud cloud' 0 (cloudOf src h).toList (fun k => (cloudOf src h).getD k 0) s2 (by omega)
      (fun k hk => toList_getElem? _ 0 k (by simpa using hk))
    intro k
    rw [r2 k, h00, hl]
    by_cases hk : k < h.cloud.toNat
    · rw [if_pos (by omega), if_pos hk]
    · rw [if_neg (by omega), if_neg hk]

/-! ## `dots_scan` -/

/-- What the two column loops check, as `DotsValid` states it. -/
theorem columns_valid (V C : Array UInt64) :
    ((∀ p, p < V.size → V.getD p 0 ≤ DOT_SEQ_MAX) ∧ (∀ p, p < C.size → CloudOk V C p)) ↔
    (C.toList.Pairwise (· < ·) ∧ (∀ k, k < V.size → V.getD k 0 ≤ DOT_SEQ_MAX) ∧
      ∀ d, d ∈ C.toList → (dotActor d).toNat < V.size ∧
        (V.getD (dotActor d).toNat 0).toNat + 1 < (dotSeq d).toNat) := by
  have hadj := pairwise_iff_adj (· < ·) (fun _ _ _ => UInt64.lt_trans) C 0
  have hgap : (∀ p, p < V.size → V.getD p 0 ≤ DOT_SEQ_MAX) → ∀ (d : UInt64),
      (dotActor d).toNat < V.size →
      (dotSeq d > V.getD (dotActor d).toNat 0 + 1 ↔
        (V.getD (dotActor d).toNat 0).toNat + 1 < (dotSeq d).toNat) := by
    intro hseqs d ha
    have hb := hseqs _ ha
    rw [UInt64.le_iff_toNat_le, seq_max_toNat] at hb
    show V.getD (dotActor d).toNat 0 + 1 < dotSeq d ↔ _
    rw [UInt64.lt_iff_toNat_lt, toNat_succ64 _ (by omega)]
  constructor
  · rintro ⟨hseqs, hcloud⟩
    refine ⟨hadj.mpr (fun p hp hps => (hcloud p hps).2.1 hp), hseqs, fun d hd => ?_⟩
    obtain ⟨p, hp, rfl⟩ := (mem_iff_getD C 0 d).mp hd
    exact ⟨(hcloud p hp).1, (hgap hseqs _ (hcloud p hp).1).mp (hcloud p hp).2.2⟩
  · rintro ⟨hsorted, hseqs, hcompact⟩
    refine ⟨hseqs, fun p hp => ?_⟩
    have hmem : C.getD p 0 ∈ C.toList := (mem_iff_getD C 0 _).mpr ⟨p, hp, rfl⟩
    have hc := hcompact _ hmem
    exact ⟨hc.1, fun hp1 => hadj.mp hsorted p hp1 hp, (hgap hseqs _ hc.1).mpr hc.2⟩

theorem entsPos_toNat (h : DotsHead) (hcol : h.at_.toNat + 8 * (h.actors.toNat + h.cloud.toNat) < 2 ^ 32) :
    (entsPos h).toNat = h.at_.toNat + 8 * h.actors.toNat + 8 * h.cloud.toNat := by
  unfold entsPos
  rw [pos8 _ _ (by rw [pos8 _ _ (by omega)]; omega), pos8 _ _ (by omega)]

/-- **The three loops of `dots_scan`**, for a header that read. The scan
returns, and its last test sees `ok` and a position that is not zero
exactly when the vector words are within 48 bits, the cloud passes the
checks of `dots_valid`, and `Scan3` holds of the entries. -/
theorem dots_scan_core (src : Array UInt8) (hs : src.size < 2 ^ 32) (hH : Head src (headAt src))
    (hat : (headAt src).at_ ≠ 0) (fuel : Nat) (hf : 2 * src.size + 32 ≤ fuel) :
    ∃ ok at', dots_scan src fuel = some (if (ok && (at' == src.size.toUInt32)) = true
        then .Ok (headAt src) else .Err .Invalid) ∧
      ((ok = true ∧ at' ≠ 0) ↔
        ((∀ p, p < (vvOf src (headAt src)).size → (vvOf src (headAt src)).getD p 0 ≤ DOT_SEQ_MAX) ∧
         (∀ p, p < (cloudOf src (headAt src)).size →
            CloudOk (vvOf src (headAt src)) (cloudOf src (headAt src)) p) ∧
         Scan3 src (headAt src) true 0 0 (entsPos (headAt src)) (headAt src).count.toNat)) ∧
      (ok = true → at' ≠ 0 → at' = posAfter src (entsPos (headAt src)) (headAt src).count.toNat) := by
  have hcol := hH.columns
  have hvs := vvOf_size src (headAt src)
  have hcs := cloudOf_size src (headAt src)
  have hV : (vvOf src (headAt src)).size < 2 ^ 32 := by rw [hvs]; exact (headAt src).actors.toNat_lt
  have hC : (cloudOf src (headAt src)).size < 2 ^ 32 := by rw [hcs]; exact (headAt src).cloud.toNat_lt
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have hcnt := hH.count
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 9 := ⟨fuel - 9, by omega⟩
  obtain ⟨ok1, i1, e1, h1⟩ := dots_valid_loop1 (vvOf src (headAt src)) hV f true 0 (by rw [hvs, h00]; omega)
  have s1 := scan_loop1_of src (headAt src) hs hcol f true 0 (ok1, i1) e1
  obtain ⟨ok2, i2, e2, h2⟩ := dots_valid_loop2 (vvOf src (headAt src)) (cloudOf src (headAt src)) hV hC f ok1 0
    (by rw [hcs, h00]; omega)
  obtain ⟨b2, s2⟩ := scan_loop2_of src (headAt src) hs hcol f ok1 0 0 (ok2, i2) e2
    (fun hh => by rw [h00] at hh; omega)
  have hadj := pairwise_iff_adj (· < ·) (fun _ _ _ => UInt64.lt_trans) (cloudOf src (headAt src)) 0
  have hsorted : ok2 = true → (cloudOf src (headAt src)).toList.Pairwise (· < ·) := by
    intro hh
    rw [hadj]
    intro p hp hps
    exact ((h2.mp hh).2 p (by simp) hps).2.1 hp
  obtain ⟨ok3, i3, at3, k3, l3, e3, hiff, hpos⟩ := scan_loop3 src (headAt src) hs hcol hH.actors (f + 9) ok2 0
    (entsPos (headAt src)) 0 0 hsorted (by simp) (by rw [h00]; omega)
  rw [h00, Nat.sub_zero] at hiff hpos
  have hne : ((headAt src).at_ == 0) = false := beq_false_of_ne hat
  have e3' : dots_scan.loop3 src (headAt src) ok2 0
      ((headAt src).at_ + DOTS_WORD * (headAt src).actors + DOTS_WORD * (headAt src).cloud) 0 0 (f + 9) =
      some (ok3, i3, at3, k3, l3) := e3
  refine ⟨ok3, at3, ?_, ?_, hpos⟩
  · unfold dots_scan
    simp only [dots_head_eq src (f + 9) (by omega), Option.bind_eq_bind, Option.bind_some, hne,
      Bool.false_eq_true, ↓reduceIte, s1, s2, e3', Option.pure_def]
  · have hp := entsPos_toNat (headAt src) (by omega)
    have hpne : entsPos (headAt src) ≠ 0 := by
      intro hz
      have hl := hH.pos
      rw [encHead_length] at hl
      rw [hz, h00] at hp; omega
    rw [hiff, h2, h1]
    simp only [h00, Nat.zero_le, true_implies, true_and]
    have hb : ((0 : UInt32) == 0) = true := rfl
    rw [hb]
    constructor
    · rintro ⟨⟨a, b⟩, _, c⟩; exact ⟨a, b, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, hpne, c⟩

theorem toList_of_At (src : Array UInt8) (L : List UInt8) (h : At src 0 L) (hl : L.length = src.size) :
    src.toList = L := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < src.size
  · rw [toList_getElem? src 0 k hk, h.2 k (by omega), Nat.zero_add]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- **What `dots_scan` accepts.** The header read; the state the encoding
holds is one `dots_valid` accepts; and the input is, byte for byte, the
canonical encoding of that state and nothing else. -/
structure Accepted (src : Array UInt8) (h : DotsHead) : Prop where
  head : Head src h
  checked : DotsChecked ⟨entsOf src h, vvOf src h, (cloudOf src h).toList⟩
  canonical : src.toList = encDots (entsOf src h) (vvOf src h).toList (cloudOf src h).toList

/-- **`dots_scan` is total, and what it accepts is canonical and valid.**
For every input of `u32` length the scan returns: `Err(.Invalid)`, or the
header it read, and then `Accepted` holds. -/
theorem dots_scan_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (fuel : Nat)
    (hf : 2 * src.size + 32 ≤ fuel) :
    dots_scan src fuel = some (.Err .Invalid) ∨
      (dots_scan src fuel = some (.Ok (headAt src)) ∧ Accepted src (headAt src)) := by
  by_cases hat : (headAt src).at_ = 0
  · left
    unfold dots_scan
    simp only [dots_head_eq src fuel (by omega), Option.bind_eq_bind, Option.bind_some, hat, beq_self_eq_true,
      ↓reduceIte, Option.pure_def]
  · have hH := headAt_spec src hs hat
    obtain ⟨ok, at', heq, hiff, hpos⟩ := dots_scan_core src hs hH hat fuel hf
    by_cases hacc : (ok && (at' == src.size.toUInt32)) = true
    · right
      rw [if_pos hacc] at heq
      refine ⟨heq, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hacc
      obtain ⟨hok, hend⟩ := hacc
      have hN := size_toUInt32 src hs
      have h00 : (0 : UInt32).toNat = 0 := rfl
      have hl := hH.pos
      have hcol := hH.columns
      rw [encHead_length] at hl
      have hne : at' ≠ 0 := by
        intro hz
        have := congrArg UInt32.toNat hend
        rw [hz, hN, h00] at this; omega
      obtain ⟨hseqs, hcloud, hsc⟩ := hiff.mp ⟨hok, hne⟩
      obtain ⟨hsorted, _, hcompact⟩ := (columns_valid _ _).mp ⟨hseqs, hcloud⟩
      have hp := entsPos_toNat (headAt src) (by omega)
      obtain ⟨hbytes, hafter⟩ := scan3_canon src (headAt src) hs hH.actors _ true 0 0 (entsPos (headAt src))
        (by omega) hsc
      have hfin : (posAfter src (entsPos (headAt src)) (headAt src).count.toNat).toNat = src.size := by
        rw [← hpos hok hne, hend, hN]
      have hvs := vvOf_size src (headAt src)
      have hcs := cloudOf_size src (headAt src)
      refine ⟨hH, ⟨⟨scan3_sorted src _ _ _ _ _ _ hsc, hsorted, by rw [hvs]; exact hH.actors, hseqs, hcompact⟩,
        fun e he => ?_⟩, ?_⟩
      · have := scan3_observed src (headAt src) hH.actors _ true 0 0 _ hsc e he
        exact ⟨this.1, by rw [hvs]; exact this.2.1, this.2.2⟩
      · have hV : (vvOf src (headAt src)).toList = wordsAt src (headAt src).at_.toNat (headAt src).actors.toNat := rfl
        have hCl : (cloudOf src (headAt src)).toList =
            wordsAt src ((headAt src).at_.toNat + 8 * (headAt src).actors.toNat) (headAt src).cloud.toNat := rfl
        have hg : gaps 0 (entsOf src (headAt src)) =
            entriesAt src (entsPos (headAt src)) (headAt src).count.toNat := gaps_sums _ 0
        have hlenE := entsOf_length src (headAt src)
        apply toList_of_At
        · unfold encDots
          rw [hg, hV, hCl, wordsAt_length, wordsAt_length, hlenE, At_append, At_append, At_append]
          refine ⟨⟨⟨hH.bytes, ?_⟩, ?_⟩, ?_⟩
          · exact At_pos (wordsAt_canon src _ _ (by omega)) (by rw [← hH.pos]; omega)
          · exact At_pos (wordsAt_canon src _ _ (by omega)) (by
              rw [List.length_append, flatMap_encW_length, wordsAt_length, ← hH.pos]; omega)
          · exact At_pos hbytes (by
              rw [List.length_append, List.length_append, flatMap_encW_length, flatMap_encW_length,
                wordsAt_length, wordsAt_length, ← hH.pos, hp]; omega)
        · rw [encDots_length, hg, hV, hCl, wordsAt_length, wordsAt_length, hlenE, ← hH.pos]
          omega
    · left
      rw [if_neg hacc] at heq
      exact heq

/-- **`dots_scan` accepts every canonical encoding of a checked state**, and
the state it then holds is that state. -/
theorem dots_scan_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (entries : Array Dotted)
    (vv cloud : Array UInt64) (hchk : DotsChecked (stateOf entries vv cloud))
    (hsrc : src.toList = encDots entries.toList vv.toList cloud.toList) (fuel : Nat)
    (hf : 2 * src.size + 32 ≤ fuel) :
    dots_scan src fuel = some (.Ok (headAt src)) ∧ entsOf src (headAt src) = entries.toList ∧
      vvOf src (headAt src) = vv ∧ cloudOf src (headAt src) = cloud ∧
      (headAt src).actors.toNat = vv.size ∧ (headAt src).cloud.toNat = cloud.size ∧
      (headAt src).count.toNat = entries.size := by
  obtain ⟨hval, hobs⟩ := hchk
  have hN := size_toUInt32 src hs
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have hAt := At_of_toList src _ hsrc
  have hsize : src.size = (encDots entries.toList vv.toList cloud.toList).length := by
    rw [← hsrc, Array.length_toList]
  rw [encDots_length] at hsize
  unfold encDots at hAt
  rw [At_append, At_append, At_append] at hAt
  obtain ⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩ := hAt
  simp only [Array.length_toList] at hA0 hA1 hA2 hA3 hsize
  have hact : vv.size ≤ 65536 := hval.actors
  have hebytes := entries_bytes (gaps 0 entries.toList)
  rw [gaps_length, Array.length_toList] at hebytes
  have hlen := encHead_length vv.size cloud.size entries.size
  have hhead := headAt_at src hs vv.size cloud.size entries.size hact hA0 (by omega) (by omega)
  have fa : (headAt src).actors.toNat = vv.size := by rw [hhead]; exact ofNat32_toNat _ (by omega)
  have fc : (headAt src).cloud.toNat = cloud.size := by rw [hhead]; exact ofNat32_toNat _ (by omega)
  have fm : (headAt src).count.toNat = entries.size := by rw [hhead]; exact ofNat32_toNat _ (by omega)
  have fp : (headAt src).at_.toNat = (encHead vv.size cloud.size entries.size).length := by
    rw [hhead]; exact ofNat32_toNat _ (by omega)
  have hV : vvOf src (headAt src) = vv := by
    unfold vvOf
    rw [fa, fp, ← Array.length_toList (xs := vv),
      wordsAt_at src vv.toList _ (At_pos hA1 (by simp))]
  have hC : cloudOf src (headAt src) = cloud := by
    unfold cloudOf
    rw [fa, fc, fp, ← Array.length_toList (xs := cloud),
      wordsAt_at src cloud.toList _ (At_pos hA2 (by
        simp only [List.length_append, flatMap_encW_length, Array.length_toList]; omega))]
  have hp := entsPos_toNat (headAt src) (by omega)
  have hpne : entsPos (headAt src) ≠ 0 := by
    intro hz; rw [hz, h00] at hp; omega
  have hA3' : At src (entsPos (headAt src)).toNat ((gaps 0 entries.toList).flatMap encEntry) :=
    At_pos hA3 (by
      simp only [List.length_append, flatMap_encW_length, Array.length_toList]; omega)
  obtain ⟨hE, hafter⟩ := entriesAt_at src hs (gaps 0 entries.toList) (entsPos (headAt src)) hpne hA3'
  rw [gaps_length, Array.length_toList] at hE hafter
  have hEnts : entsOf src (headAt src) = entries.toList := by
    unfold entsOf
    rw [fm, hE, sums_gaps]
  have hat : (headAt src).at_ ≠ 0 := by
    intro hz; rw [hz, h00] at fp; omega
  have hH := headAt_spec src hs hat
  obtain ⟨ok, at', heq, hiff, hpos⟩ := dots_scan_core src hs hH hat fuel hf
  have hsc : Scan3 src (headAt src) true 0 0 (entsPos (headAt src)) (headAt src).count.toNat := by
    rw [fm, ← Array.length_toList (xs := entries)]
    apply scan3_of src (headAt src) hs entries.toList true 0 0 _ hpne hA3'
      (fun e _ => ⟨by rw [UInt64.le_iff_toNat_le]; exact Nat.zero_le _, Or.inl rfl⟩) ?_ hval.entries_sorted
    intro e he
    have := hobs e he
    rw [hV, hC, fa]
    exact this
  have hcols := (columns_valid (vvOf src (headAt src)) (cloudOf src (headAt src))).mpr (by
    rw [hV, hC]; exact ⟨hval.cloud_sorted, hval.seqs, hval.compact⟩)
  obtain ⟨hok, hne⟩ := hiff.mpr ⟨hcols.1, hcols.2, hsc⟩
  have hend : at' = src.size.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hpos hok hne, fm, hafter, hN]; omega
  refine ⟨?_, hEnts, hV, hC, fa, fc, fm⟩
  rw [heq, if_pos (by simp [hok, hend])]

/-- **`dots_scan` refuses only what is not an encoding.** A refused input
is not the canonical encoding of any state `dots_valid` accepts. -/
theorem dots_scan_reject (src : Array UInt8) (hs : src.size < 2 ^ 32) (fuel : Nat)
    (hf : 2 * src.size + 32 ≤ fuel) (h : dots_scan src fuel = some (.Err .Invalid))
    (entries : Array Dotted) (vv cloud : Array UInt64) (hchk : DotsChecked (stateOf entries vv cloud)) :
    src.toList ≠ encDots entries.toList vv.toList cloud.toList := by
  intro hsrc
  have := (dots_scan_encoded src hs entries vv cloud hchk hsrc fuel hf).1
  rw [h] at this
  cases this

/-! ## `dots_decode` -/

/-- **`dots_decode`, every outcome.** For an input and storage of `u32`
length the decoder returns, and:

* the scan refused the input: `Err(.Invalid)`;
* the input is `Accepted` but holds another number of actors than
  `len(vv)`: `Err(.ShapeMismatch)`;
* it is `Accepted` for `len(vv)` actors but the entries or the cloud do not
  fit: `Err(.Full)`;
* otherwise `Ok` with the two counts, the entries at `entries[0:count]`,
  the vector in `vv` and the cloud at `cloud[0:cloud count]`, the storage
  after them as it was.

Every error returns the three arrays as they were. -/
theorem dots_decode_spec (entries : Array Dotted) (vv cloud : Array UInt64) (src : Array UInt8)
    (hs : src.size < 2 ^ 32) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32)
    (fuel : Nat) (hf : 2 * src.size + 32 ≤ fuel) :
    ∃ r entries' vv' cloud', dots_decode entries vv cloud src fuel = some (r, entries', vv', cloud') ∧
      ((dots_scan src fuel = some (.Err .Invalid) ∧ r = .Err .Invalid ∧
          entries' = entries ∧ vv' = vv ∧ cloud' = cloud) ∨
       (Accepted src (headAt src) ∧
         (((headAt src).actors.toNat ≠ vv.size ∧ r = .Err .ShapeMismatch ∧
            entries' = entries ∧ vv' = vv ∧ cloud' = cloud) ∨
          ((headAt src).actors.toNat = vv.size ∧
            (entries.size < (headAt src).count.toNat ∨ cloud.size < (headAt src).cloud.toNat) ∧
            r = .Err .Full ∧ entries' = entries ∧ vv' = vv ∧ cloud' = cloud) ∨
          ((headAt src).actors.toNat = vv.size ∧ (headAt src).count.toNat ≤ entries.size ∧
            (headAt src).cloud.toNat ≤ cloud.size ∧
            r = .Ok ⟨(headAt src).count, (headAt src).cloud⟩ ∧
            entries'.toList = entsOf src (headAt src) ++ entries.toList.drop (headAt src).count.toNat ∧
            vv' = vvOf src (headAt src) ∧
            cloud'.toList = (cloudOf src (headAt src)).toList ++
              cloud.toList.drop (headAt src).cloud.toNat)))) := by
  unfold dots_decode
  rcases dots_scan_spec src hs fuel hf with hscan | ⟨hscan, hacc⟩
  · simp only [hscan, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact ⟨_, _, _, _, rfl, Or.inl ⟨trivial, rfl, rfl, rfl, rfl⟩⟩
  · simp only [hscan, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    by_cases hshape : (headAt src).actors.toNat = vv.size
    · have hb : ((headAt src).actors != vv.size.toUInt32) = false := by
        rw [bne_eq_false_iff_eq]
        apply UInt32.toNat.inj
        rw [size_toUInt32 vv hv]; exact hshape
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      by_cases hfull : (decide ((headAt src).count > entries.size.toUInt32) ||
          decide ((headAt src).cloud > cloud.size.toUInt32)) = true
      · simp only [hfull, ↓reduceIte, Option.bind_some]
        refine ⟨_, _, _, _, rfl, Or.inr ⟨hacc, Or.inr (Or.inl ⟨hshape, ?_, rfl, rfl, rfl, rfl⟩)⟩⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hfull
        rcases hfull with h1 | h1
        · left
          have : entries.size.toUInt32 < (headAt src).count := h1
          rw [UInt32.lt_iff_toNat_lt, size_toUInt32 entries he] at this; exact this
        · right
          have : cloud.size.toUInt32 < (headAt src).cloud := h1
          rw [UInt32.lt_iff_toNat_lt, size_toUInt32 cloud hcl] at this; exact this
      · have hfit : (headAt src).count.toNat ≤ entries.size ∧ (headAt src).cloud.toNat ≤ cloud.size := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfull
          obtain ⟨h1, h2⟩ := hfull
          have h1' : ¬ entries.size.toUInt32 < (headAt src).count := h1
          have h2' : ¬ cloud.size.toUInt32 < (headAt src).cloud := h2
          rw [UInt32.lt_iff_toNat_lt, size_toUInt32 entries he] at h1'
          rw [UInt32.lt_iff_toNat_lt, size_toUInt32 cloud hcl] at h2'
          omega
        have hcol := hacc.head.columns
        have hcnt := hacc.head.count
        obtain ⟨entries', vv', cloud', efill, r1, r2, r3⟩ := dots_fill_spec src (headAt src) hs hcol entries vv
          cloud hfit.1 (by omega) hfit.2 fuel (by omega)
        simp only [hfull, Bool.false_eq_true, ↓reduceIte, efill, Option.bind_some]
        refine ⟨_, _, _, _, rfl, Or.inr ⟨hacc, Or.inr (Or.inr ⟨hshape, hfit.1, hfit.2, rfl, r1, ?_, r3⟩)⟩⟩
        rw [hshape, List.drop_eq_nil_of_le (by simp), List.append_nil] at r2
        exact Array.toList_inj.mp r2
    · have hb : ((headAt src).actors != vv.size.toUInt32) = true := by
        rw [bne_iff_ne]
        intro hh
        apply hshape
        rw [hh, size_toUInt32 vv hv]
      simp only [hb, ↓reduceIte, Option.bind_some]
      exact ⟨_, _, _, _, rfl, Or.inr ⟨hacc, Or.inl ⟨hshape, rfl, rfl, rfl, rfl⟩⟩⟩

/-- **`decode(encode(s)) = s`, on the bytes.** Decoding the canonical
encoding of a state `dots_valid` accepts, into storage of the same replica
count that holds it, returns the two counts and stores that state. -/
theorem dots_decode_encoded (entries : Array Dotted) (vv cloud : Array UInt64) (src : Array UInt8)
    (hs : src.size < 2 ^ 32) (hchk : DotsChecked (stateOf entries vv cloud))
    (hsrc : src.toList = encDots entries.toList vv.toList cloud.toList)
    (entries2 : Array Dotted) (vv2 cloud2 : Array UInt64) (he2 : entries2.size < 2 ^ 32)
    (hv2 : vv2.size = vv.size) (hcl2 : cloud2.size < 2 ^ 32) (hfe : entries.size ≤ entries2.size)
    (hfc : cloud.size ≤ cloud2.size) (fuel : Nat) (hf : 2 * src.size + 32 ≤ fuel) :
    ∃ entries' cloud', dots_decode entries2 vv2 cloud2 src fuel =
        some (.Ok ⟨entries.size.toUInt32, cloud.size.toUInt32⟩, entries', vv, cloud') ∧
      entries'.toList = entries.toList ++ entries2.toList.drop entries.size ∧
      cloud'.toList = cloud.toList ++ cloud2.toList.drop cloud.size := by
  obtain ⟨hscan, hE, hV, hC, fa, fc, fm⟩ := dots_scan_encoded src hs entries vv cloud hchk hsrc fuel hf
  have hv2' : vv2.size < 2 ^ 32 := by
    rw [hv2, ← fa]; exact (headAt src).actors.toNat_lt
  obtain ⟨r, entries', vv', cloud', heq, hcases⟩ := dots_decode_spec entries2 vv2 cloud2 src hs he2 hv2' hcl2
    fuel hf
  rcases hcases with ⟨hbad, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨_, _, _, hr, r1, r2, r3⟩⟩
  · rw [hscan] at hbad; cases hbad
  · exact absurd (by rw [fa, hv2]) hbad
  · omega
  · refine ⟨entries', cloud', ?_, by rw [r1, hE, fm], by rw [r3, hC, fc]⟩
    rw [heq, hr, r2, hV, ← fm, ← fc, toUInt32_toNat, toUInt32_toNat]

theorem extract_of_wrote (dst dst' : Array UInt8) (L : List UInt8) (h : Wrote dst dst' 0 L) :
    (dst'.extract 0 L.length).toList = L := by
  obtain ⟨_, hAt, _⟩ := h
  apply List.ext_getElem?
  intro k
  rw [Array.getElem?_toList, Array.getElem?_extract]
  have hsz := hAt.1
  by_cases hk : k < L.length
  · rw [if_pos (by omega), hAt.2 k hk, Nat.zero_add, getD_getElem dst' k 0 (by omega),
      Array.getElem?_eq_getElem (by omega)]
  · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]

/-- **The round trip through the extracted functions.** For a state
`dots_valid` accepts and a destination that holds its encoding,
`dots_encode` returns the length `n`; `dots_decode` of exactly the `n`
bytes written, into storage of the same replica count that holds the
state, returns its two counts and stores the state: the entries and the
cloud at the front of their arrays, the vector whole. -/
theorem dots_encode_decode (dst : Array UInt8) (entries : Array Dotted) (vv cloud : Array UInt64)
    (hs : dst.size < 2 ^ 32) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcl : cloud.size < 2 ^ 32)
    (hchk : DotsChecked (stateOf entries vv cloud))
    (hfit : (encDots entries.toList vv.toList cloud.toList).length ≤ dst.size)
    (entries2 : Array Dotted) (vv2 cloud2 : Array UInt64) (he2 : entries2.size < 2 ^ 32)
    (hv2 : vv2.size = vv.size) (hcl2 : cloud2.size < 2 ^ 32) (hfe : entries.size ≤ entries2.size)
    (hfc : cloud.size ≤ cloud2.size) (fuel : Nat)
    (hf : 2 * dst.size + entries.size + vv.size + cloud.size + 32 ≤ fuel) :
    ∃ n dst' entries' cloud', dots_encode dst entries vv cloud fuel = some (.Ok n, dst') ∧
      n.toNat = (encDots entries.toList vv.toList cloud.toList).length ∧
      dots_decode entries2 vv2 cloud2 (dst'.extract 0 n.toNat) fuel =
        some (.Ok ⟨entries.size.toUInt32, cloud.size.toUInt32⟩, entries', vv, cloud') ∧
      entries'.toList = entries.toList ++ entries2.toList.drop entries.size ∧
      cloud'.toList = cloud.toList ++ cloud2.toList.drop cloud.size := by
  obtain ⟨r, dst', heq, hcases⟩ := dots_encode_spec dst entries vv cloud hs he hv hcl fuel (by omega)
  rcases hcases with ⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨_, n, hr, hn, hw⟩
  · exact absurd hchk hbad
  · omega
  · have hsrc := extract_of_wrote dst dst' _ hw
    rw [← hn] at hsrc
    have hsz : (dst'.extract 0 n.toNat).size ≤ dst.size := by
      rw [Array.size_extract, hw.1]; omega
    obtain ⟨entries', cloud', hdec, r1, r3⟩ := dots_decode_encoded entries vv cloud (dst'.extract 0 n.toNat)
      (by omega) hchk hsrc entries2 vv2 cloud2 he2 hv2 hcl2 hfe hfc fuel (by omega)
    exact ⟨n, dst', entries', cloud', by rw [heq, hr], hn, hdec, r1, r3⟩

/-- **`encode(decode(b)) = b`.** Whatever `dots_scan` accepts, `dots_encode`
of the state it holds writes back, byte for byte. -/
theorem dots_decode_encode (src : Array UInt8) (hs : src.size < 2 ^ 32) (hacc : Accepted src (headAt src))
    (dst : Array UInt8) (hd : dst.size < 2 ^ 32) (hfit : src.size ≤ dst.size) (fuel : Nat)
    (hf : 3 * src.size + 12 ≤ fuel) :
    ∃ n dst', dots_encode dst (entsOf src (headAt src)).toArray (vvOf src (headAt src))
        (cloudOf src (headAt src)) fuel = some (.Ok n, dst') ∧ n.toNat = src.size ∧
      Wrote dst dst' 0 src.toList := by
  have hcol := hacc.head.columns
  have hcnt := hacc.head.count
  have hvs := vvOf_size src (headAt src)
  have hcs := cloudOf_size src (headAt src)
  have hes : (entsOf src (headAt src)).toArray.size = (headAt src).count.toNat := by
    simp [entsOf_length]
  have hlen : (encDots (entsOf src (headAt src)) (vvOf src (headAt src)).toList
      (cloudOf src (headAt src)).toList).length = src.size := by
    rw [← hacc.canonical, Array.length_toList]
  obtain ⟨r, dst', heq, hcases⟩ := dots_encode_spec dst (entsOf src (headAt src)).toArray
    (vvOf src (headAt src)) (cloudOf src (headAt src)) hd (by omega) (by omega) (by omega) fuel (by omega)
  simp only [List.toList_toArray] at hcases
  rcases hcases with ⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨_, n, hr, hn, hw⟩
  · exact absurd hacc.checked hbad
  · omega
  · exact ⟨n, dst', by rw [heq, hr], by rw [hn, hlen], by rw [hacc.canonical]; exact hw⟩

end Oak.Stdlib.Crdt.CodecRefinement
