import Oak.Stdlib.CrdtCodecDecodeRefinement

/-!
# Oak.Stdlib.CrdtCodecWordsRefinement — the register and counter codecs

Continues `CrdtCodecDecodeRefinement.lean` over the extracted codec of
`stdlib/crdt_codec.oak` for the types whose encoding is a run of LEB128
integers after the header: the max/min register and the hybrid logical
clock (`reg_*`), the LWW register (`lww_*`), and the word vectors
(`words_*`: the G-Counter and any version vector, the PN-Counter, the
bounded counter). For every input of `u32` length.

* `valsAt`, `posV`, `vals_at`, `vals_canon`: a run of integers that is in
  place reads as itself, and a run that reads is in place as the shortest
  encodings of the values read.
* `encReg`, `encLww`, `encWords`: the byte models.
* `reg_encode_spec`, `lww_encode_spec`, `words_encode_spec`: every outcome
  of the encoders — `Err(.Full)` with the destination as it was, or the
  canonical bytes written from position 0 and nothing after them.
  `words_size_spec`: `words_size` is their length.
* `reg_decode_spec`, `lww_decode_spec`, `words_scan_spec`: the decoders
  return for every input, and what they accept is byte for byte the
  canonical encoding of what they return.
* `reg_decode_encoded`, `lww_decode_encoded`, `words_scan_encoded`: they
  accept every canonical encoding.
* `words_fill_spec`, `words_decode_spec`: every outcome of `words_decode`.
* `reg_encode_decode`, `lww_encode_decode`, `words_encode_decode`:
  `decode(encode(s)) = s` through the extracted functions.
* `gcounter_encode_eq`, `gcounter_decode_eq`, `pncounter_encode_eq`,
  `pncounter_decode_eq`, `bcounter_encode_eq`, `bcounter_decode_eq`: the
  three counters are `words_*` under their type byte, the PN-Counter and
  the bounded counter behind `words_shaped`. `shaped_gcounter`,
  `shaped_pncounter`, `words_shaped_total`.

`words_shaped` for the bounded counter is `bcounter_shape`; the theorems
here take its verdict as it is, and `CrdtCodecShapeRefinement.lean`
characterizes it (the length is `n * n + n`).
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.CodecRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.SyncRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## Runs of integers -/

/-- The `n` integers read from `at_` on. -/
def valsAt (src : Array UInt8) : UInt32 → Nat → List UInt64
  | _, 0 => []
  | at_, n + 1 => (getV src at_).value :: valsAt src (getV src at_).next n

/-- The position after `n` integers read from `at_` on; 0 when a read
failed. -/
def posV (src : Array UInt8) : UInt32 → Nat → UInt32
  | at_, 0 => at_
  | at_, n + 1 => posV src (getV src at_).next n

theorem valsAt_length (src : Array UInt8) (n : Nat) : ∀ at_, (valsAt src at_ n).length = n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro at_; simp [valsAt, ih]

theorem posV_zero (src : Array UInt8) : ∀ n, posV src 0 n = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show posV src (getV src 0).next n = 0
    rw [getV_zero]; exact ih

theorem vals_bytes (ws : List UInt64) : ws.length ≤ (ws.flatMap encV).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have := encV_pos w
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- Integers that are in place read as themselves. -/
theorem vals_at (src : Array UInt8) (hs : src.size < 2 ^ 32) : ∀ (ws : List UInt64) (at_ : UInt32),
    at_ ≠ 0 → At src at_.toNat (ws.flatMap encV) →
    valsAt src at_ ws.length = ws ∧
      (posV src at_ ws.length).toNat = at_.toNat + (ws.flatMap encV).length := by
  intro ws
  induction ws with
  | nil => intro _ _ _; exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    intro at_ hat h
    rw [List.flatMap_cons, At_append] at h
    obtain ⟨nx, hg, hnx⟩ := getV_at src hs at_ hat w h.1
    have h00 : (0 : UInt32).toNat = 0 := rfl
    have hp := encV_pos w
    have hnx' : nx ≠ 0 := fun hh => by rw [hh, h00] at hnx; omega
    obtain ⟨i1, i2⟩ := ih nx hnx' (by rw [hnx]; exact h.2)
    simp only [List.length_cons, valsAt, posV, hg, List.flatMap_cons, List.length_append]
    exact ⟨by rw [i1], by rw [i2]; omega⟩

/-- **Integers that read are canonical**: when `n` reads from `at_` end at
a position that is not zero, the bytes from `at_` are the shortest
encodings of the values read, one after the other. -/
theorem vals_canon (src : Array UInt8) (hs : src.size < 2 ^ 32) : ∀ (n : Nat) (at_ : UInt32),
    at_.toNat ≤ src.size → posV src at_ n ≠ 0 →
    At src at_.toNat ((valsAt src at_ n).flatMap encV) ∧
      (posV src at_ n).toNat = at_.toNat + ((valsAt src at_ n).flatMap encV).length := by
  intro n
  induction n with
  | zero => intro at_ hle _; exact ⟨At_nil src _ hle, rfl⟩
  | succ n ih =>
    intro at_ hle hne
    have hnx : (getV src at_).next ≠ 0 := by
      intro hz
      apply hne
      show posV src (getV src at_).next n = 0
      rw [hz]; exact posV_zero src n
    obtain ⟨_, c1, c2⟩ := getV_canon src hs at_ hnx
    obtain ⟨i1, i2⟩ := ih (getV src at_).next (by have := c1.1; omega) hne
    simp only [valsAt, posV, List.flatMap_cons, List.length_append]
    exact ⟨(At_append _ _ _ _).mpr ⟨c1, by rw [← c2]; exact i1⟩, by rw [i2]; omega⟩

theorem enc_open_eq (src : Array UInt8) (tag : UInt32) (fuel : Nat) :
    enc_open src tag fuel = some (openAt src tag) := rfl

theorem size32_end (src : Array UInt8) (hs : src.size < 2 ^ 32) (x : UInt32)
    (h : x = src.size.toUInt32) : x.toNat = src.size := by
  rw [h, size_toUInt32 src hs]

/-! ## Registers -/

/-- The canonical bytes of a max or min register, or a hybrid logical
clock: one word. -/
def encReg (v : UInt64) : List UInt8 := [1, 5] ++ encV v

/-- The canonical bytes of an LWW register: its three fields. -/
def encLww (s : Lww) : List UInt8 := [1, 4] ++ encV s.ts ++ encV s.actor ++ encV s.value

/-- **`reg_encode`, every outcome**: `Err(.Full)` and the destination as it
was when the canonical bytes do not fit, otherwise they are written from
position 0, their length is returned and every later byte is as it was. -/
theorem reg_encode_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (v : UInt64) (fuel : Nat)
    (hf : 10 ≤ fuel) :
    ∃ r dst', reg_encode dst v fuel = some (r, dst') ∧
      ((dst.size < (encReg v).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (∃ n, r = .Ok n ∧ n.toNat = (encReg v).length ∧ Wrote dst dst' 0 (encReg v))) := by
  obtain ⟨r1, e1, h1⟩ := enc_size_spec v fuel hf
  rw [← encV_length] at h1
  have hd : dst.size.toUInt32.toUInt64.toNat = dst.size := by
    rw [UInt32.toNat_toUInt64, size_toUInt32 dst hs]
  have h2' : ENC_HEAD.toUInt64.toNat = 2 := rfl
  have t1 := encV_le v
  have hS : (ENC_HEAD.toUInt64 + r1).toNat = (encReg v).length := by
    simp only [UInt64.toNat_add, h2', encReg, List.length_append, List.length_cons, List.length_nil]; omega
  unfold reg_encode reg_encoded_size
  simp only [e1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hfull : ENC_HEAD.toUInt64 + r1 > dst.size.toUInt32.toUInt64
  · simp only [hfull, decide_true, ↓reduceIte, Option.bind_some]
    refine ⟨_, _, rfl, Or.inl ⟨?_, rfl, rfl⟩⟩
    have : dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + r1 := hfull
    rw [UInt64.lt_iff_toNat_lt, hd, hS] at this; exact this
  · have hfit : (encReg v).length ≤ dst.size := by
      have : ¬ dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + r1 := hfull
      rw [UInt64.lt_iff_toNat_lt, hd, hS] at this; omega
    have hlen : (encReg v).length = 2 + (encV v).length := by simp [encReg]; omega
    have h22 : (2 : UInt32).toNat = 2 := rfl
    obtain ⟨d0, e0, w0⟩ := open_put_wrote dst ENC_REG (by omega) fuel
    obtain ⟨n1, d1, e2, hn1, w1⟩ := enc_put_wrote d0 (by rw [w0.1]; exact hs) 2 v
      (by rw [w0.1, h22]; omega) fuel hf
    simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte, e0, e2, Option.bind_some]
    have hT : [1, ENC_REG.toUInt8] = ([1, 5] : List UInt8) := rfl
    rw [hT] at w0
    exact ⟨_, _, rfl, Or.inr ⟨n1, rfl, by rw [hn1, hlen, h22], w0.trans w1 (by simp [h22])⟩⟩

/-- **What `reg_decode` accepts is canonical**: the decoder returns for
every input, and an accepted input is byte for byte the encoding of the
value returned. -/
theorem reg_decode_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (fuel : Nat) (hf : 11 ≤ fuel) :
    reg_decode src fuel = some (.Err .Invalid) ∨
      ∃ v, reg_decode src fuel = some (.Ok v) ∧ src.toList = encReg v := by
  unfold reg_decode
  simp only [enc_open_eq, enc_get_eq src _ fuel hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hc : (((getV src (openAt src ENC_REG)).next != 0) &&
      ((getV src (openAt src ENC_REG)).next == src.size.toUInt32)) = true
  · right
    simp only [hc, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨hne, hend⟩ := hc
    obtain ⟨a0, a1, a2⟩ := getV_canon src hs _ hne
    obtain ⟨ho, hbytes⟩ := openAt_ne_zero src hs ENC_REG (by decide) a0
    rw [ho] at a1 a2 hend
    have h22 : (2 : UInt32).toNat = 2 := rfl
    have hT : [1, ENC_REG.toUInt8] = ([1, 5] : List UInt8) := rfl
    rw [hT] at hbytes
    rw [ho]
    apply toList_of_At
    · exact (At_append _ _ _ _).mpr ⟨hbytes, At_pos a1 (by simp [h22])⟩
    · rw [encReg, List.length_append, ← size32_end src hs _ hend, a2, h22]; rfl
  · left
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- **`reg_decode` reads every canonical encoding.** -/
theorem reg_decode_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (v : UInt64)
    (hsrc : src.toList = encReg v) (fuel : Nat) (hf : 11 ≤ fuel) : reg_decode src fuel = some (.Ok v) := by
  have hAt := At_of_toList src _ hsrc
  have hsize : src.size = (encReg v).length := by rw [← hsrc, Array.length_toList]
  unfold encReg at hAt hsize
  rw [At_append] at hAt
  have hT : ([1, 5] : List UInt8) = [1, ENC_REG.toUInt8] := rfl
  have ho := openAt_at src hs ENC_REG (by decide) (hT ▸ hAt.1)
  have h22 : (2 : UInt32).toNat = 2 := rfl
  obtain ⟨nx, hg, hnx⟩ := getV_at src hs 2 (by decide) v (At_pos hAt.2 (by simp [h22]))
  have hend : nx = src.size.toUInt32 := by
    apply UInt32.toNat.inj
    rw [hnx, size_toUInt32 src hs, hsize, h22]; simp; omega
  have hne : nx ≠ 0 := by
    intro hz
    have h00 : (0 : UInt32).toNat = 0 := rfl
    rw [hz, h00] at hnx; omega
  unfold reg_decode
  simp only [enc_open_eq, enc_get_eq src _ fuel hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    ho, hg]
  rw [if_pos (by rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨hne, hend⟩)]

/-- **The register round trip through the extracted functions.** -/
theorem reg_encode_decode (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (v : UInt64)
    (hfit : (encReg v).length ≤ dst.size) (fuel : Nat) (hf : 11 ≤ fuel) :
    ∃ n dst', reg_encode dst v fuel = some (.Ok n, dst') ∧ n.toNat = (encReg v).length ∧
      reg_decode (dst'.extract 0 n.toNat) fuel = some (.Ok v) := by
  obtain ⟨r, dst', heq, hcases⟩ := reg_encode_spec dst hs v fuel (by omega)
  rcases hcases with ⟨hbad, _⟩ | ⟨n, hr, hn, hw⟩
  · omega
  · have hsrc := extract_of_wrote dst dst' _ hw
    rw [← hn] at hsrc
    refine ⟨n, dst', by rw [heq, hr], hn, reg_decode_encoded _ ?_ v hsrc fuel hf⟩
    rw [Array.size_extract, hw.1]; omega

theorem encLww_length (s : Lww) :
    (encLww s).length = 2 + (encV s.ts).length + (encV s.actor).length + (encV s.value).length := by
  simp [encLww]; omega

/-- **`lww_encode`, every outcome.** -/
theorem lww_encode_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (s : Lww) (fuel : Nat)
    (hf : 10 ≤ fuel) :
    ∃ r dst', lww_encode dst s fuel = some (r, dst') ∧
      ((dst.size < (encLww s).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (∃ n, r = .Ok n ∧ n.toNat = (encLww s).length ∧ Wrote dst dst' 0 (encLww s))) := by
  obtain ⟨r1, e1, h1⟩ := enc_size_spec s.ts fuel hf
  obtain ⟨r2, e2, h2⟩ := enc_size_spec s.actor fuel hf
  obtain ⟨r3, e3, h3⟩ := enc_size_spec s.value fuel hf
  rw [← encV_length] at h1 h2 h3
  have hd : dst.size.toUInt32.toUInt64.toNat = dst.size := by
    rw [UInt32.toNat_toUInt64, size_toUInt32 dst hs]
  have h2' : ENC_HEAD.toUInt64.toNat = 2 := rfl
  have t1 := encV_le s.ts
  have t2 := encV_le s.actor
  have t3 := encV_le s.value
  have hlen := encLww_length s
  have hS : (ENC_HEAD.toUInt64 + r1 + r2 + r3).toNat = (encLww s).length := by
    simp only [UInt64.toNat_add, h2', hlen]; omega
  unfold lww_encode lww_encoded_size
  simp only [e1, e2, e3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hfull : ENC_HEAD.toUInt64 + r1 + r2 + r3 > dst.size.toUInt32.toUInt64
  · simp only [hfull, decide_true, ↓reduceIte, Option.bind_some]
    refine ⟨_, _, rfl, Or.inl ⟨?_, rfl, rfl⟩⟩
    have : dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + r1 + r2 + r3 := hfull
    rw [UInt64.lt_iff_toNat_lt, hd, hS] at this; exact this
  · have hfit : (encLww s).length ≤ dst.size := by
      have : ¬ dst.size.toUInt32.toUInt64 < ENC_HEAD.toUInt64 + r1 + r2 + r3 := hfull
      rw [UInt64.lt_iff_toNat_lt, hd, hS] at this; omega
    have h22 : (2 : UInt32).toNat = 2 := rfl
    obtain ⟨d0, e0, w0⟩ := open_put_wrote dst ENC_LWW (by omega) fuel
    have s0 : d0.size = dst.size := w0.1
    obtain ⟨n1, d1, p1, hn1, w1⟩ := enc_put_wrote d0 (by omega) 2 s.ts (by rw [h22]; omega) fuel hf
    have s1 : d1.size = dst.size := by rw [w1.1, s0]
    obtain ⟨n2, d2, p2, hn2, w2⟩ := enc_put_wrote d1 (by omega) n1 s.actor (by omega) fuel hf
    have s2 : d2.size = dst.size := by rw [w2.1, s1]
    obtain ⟨n3, d3, p3, hn3, w3⟩ := enc_put_wrote d2 (by omega) n2 s.value (by omega) fuel hf
    simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte, e0, p1, p2, p3, Option.bind_some]
    have hT : [1, ENC_LWW.toUInt8] = ([1, 4] : List UInt8) := rfl
    rw [hT] at w0
    rw [h22] at hn1 w1
    have wA := w0.trans w1 (by simp)
    have wB := wA.trans w2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have wC := wB.trans w3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    exact ⟨_, _, rfl, Or.inr ⟨n3, rfl, by rw [hlen]; omega, wC⟩⟩

/-- **What `lww_decode` accepts is canonical.** -/
theorem lww_decode_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (fuel : Nat) (hf : 11 ≤ fuel) :
    lww_decode src fuel = some (.Err .Invalid) ∨
      ∃ s, lww_decode src fuel = some (.Ok s) ∧ src.toList = encLww s := by
  unfold lww_decode
  simp only [enc_open_eq, enc_get_eq src _ fuel hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hc : (((getV src (getV src (getV src (openAt src ENC_LWW)).next).next).next != 0) &&
      ((getV src (getV src (getV src (openAt src ENC_LWW)).next).next).next == src.size.toUInt32)) = true
  · right
    simp only [hc, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨hne, hend⟩ := hc
    obtain ⟨c0, c1, c2⟩ := getV_canon src hs _ hne
    obtain ⟨b0, b1, b2⟩ := getV_canon src hs _ c0
    obtain ⟨a0, a1, a2⟩ := getV_canon src hs _ b0
    obtain ⟨ho, hbytes⟩ := openAt_ne_zero src hs ENC_LWW (by decide) a0
    have hsz := size32_end src hs _ hend
    rw [ho] at a1 a2 b1 b2 c1 c2 hsz
    have h22 : (2 : UInt32).toNat = 2 := rfl
    rw [h22] at a1 a2
    have hT : [1, ENC_LWW.toUInt8] = ([1, 4] : List UInt8) := rfl
    rw [hT] at hbytes
    rw [ho]
    apply toList_of_At
    · unfold encLww
      rw [At_append, At_append, At_append]
      refine ⟨⟨⟨hbytes, a1⟩, ?_⟩, ?_⟩
      · rw [a2] at b1
        exact At_pos b1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      · rw [b2, a2] at c1
        exact At_pos c1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    · rw [encLww_length]; dsimp only; omega
  · left
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- **`lww_decode` reads every canonical encoding.** -/
theorem lww_decode_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (s : Lww)
    (hsrc : src.toList = encLww s) (fuel : Nat) (hf : 11 ≤ fuel) : lww_decode src fuel = some (.Ok s) := by
  have hAt := At_of_toList src _ hsrc
  have hsize : src.size = (encLww s).length := by rw [← hsrc, Array.length_toList]
  rw [encLww_length] at hsize
  unfold encLww at hAt
  rw [At_append, At_append, At_append] at hAt
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hAt
  have hT : ([1, 4] : List UInt8) = [1, ENC_LWW.toUInt8] := rfl
  have ho := openAt_at src hs ENC_LWW (by decide) (hT ▸ h0)
  have h22 : (2 : UInt32).toNat = 2 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have p1 := encV_pos s.ts
  have p2 := encV_pos s.actor
  have p3 := encV_pos s.value
  obtain ⟨n1, g1, hn1⟩ := getV_at src hs 2 (by decide) s.ts (At_pos h1 (by simp [h22]))
  have hn1' : n1 ≠ 0 := fun hh => by rw [hh, h00] at hn1; omega
  obtain ⟨n2, g2, hn2⟩ := getV_at src hs n1 hn1' s.actor (At_pos h2 (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega))
  have hn2' : n2 ≠ 0 := fun hh => by rw [hh, h00] at hn2; omega
  obtain ⟨n3, g3, hn3⟩ := getV_at src hs n2 hn2' s.value (At_pos h3 (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega))
  have hn3' : n3 ≠ 0 := fun hh => by rw [hh, h00] at hn3; omega
  have hend : n3 = src.size.toUInt32 := by
    apply UInt32.toNat.inj
    rw [size_toUInt32 src hs]; omega
  unfold lww_decode
  simp only [enc_open_eq, enc_get_eq src _ fuel hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    ho, g1, g2, g3]
  rw [if_pos (by rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨hn3', hend⟩)]

/-- **The LWW register round trip through the extracted functions.** -/
theorem lww_encode_decode (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (s : Lww)
    (hfit : (encLww s).length ≤ dst.size) (fuel : Nat) (hf : 11 ≤ fuel) :
    ∃ n dst', lww_encode dst s fuel = some (.Ok n, dst') ∧ n.toNat = (encLww s).length ∧
      lww_decode (dst'.extract 0 n.toNat) fuel = some (.Ok s) := by
  obtain ⟨r, dst', heq, hcases⟩ := lww_encode_spec dst hs s fuel (by omega)
  rcases hcases with ⟨hbad, _⟩ | ⟨n, hr, hn, hw⟩
  · omega
  · have hsrc := extract_of_wrote dst dst' _ hw
    rw [← hn] at hsrc
    refine ⟨n, dst', by rw [heq, hr], hn, lww_decode_encoded _ ?_ s hsrc fuel hf⟩
    rw [Array.size_extract, hw.1]; omega

/-! ## Word vectors: the G-Counter, the PN-Counter and the bounded counter -/

/-- The canonical bytes of a word vector of type `tag`: the header, the
count, each word. -/
def encWords (tag : UInt8) (ws : List UInt64) : List UInt8 :=
  [1, tag] ++ encV (UInt64.ofNat ws.length) ++ ws.flatMap encV

theorem encWords_length (tag : UInt8) (ws : List UInt64) :
    (encWords tag ws).length = 2 + (encV (UInt64.ofNat ws.length)).length + (ws.flatMap encV).length := by
  simp [encWords]; omega

theorem vals_bytes_le (ws : List UInt64) : (ws.flatMap encV).length ≤ 10 * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have := encV_le w
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem wsize_loop (ws : Array UInt64) (fuel : Nat) :
    ∀ (size : UInt64) (i : UInt32), i.toNat ≤ ws.size → ws.size < 2 ^ 32 →
    size.toNat + 10 * (ws.size - i.toNat) < 2 ^ 64 → (ws.size - i.toNat) + 10 < fuel →
    ∃ size' i', words_size.loop1 ws size i fuel = some (size', i') ∧
      size'.toNat = size.toNat + ((ws.toList.drop i.toNat).flatMap encV).length := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro size i hi hws hsz hf
    unfold words_size.loop1
    by_cases hc : i.toNat < ws.size
    · have hcd : decide (i < ws.size.toUInt32) = true := decide_eq_true ((lt_size_iff ws hws i).mpr hc)
      obtain ⟨r1, e1, h1⟩ := enc_size_spec (ws.getD i.toNat 0) fuel (by omega)
      rw [← encV_length] at h1
      have hle := encV_le (ws.getD i.toNat 0)
      have hi1 := toNat_succ i (by omega)
      have hnew : (size + r1).toNat = size.toNat + (encV (ws.getD i.toNat 0)).length := by
        rw [UInt64.toNat_add]; omega
      obtain ⟨size', i', e2, h2⟩ := ih (size + r1) (i + 1) (by omega) hws (by omega) (by omega)
      simp only [hcd, ↓reduceIte, e1, e2, Option.bind_eq_bind, Option.bind_some]
      refine ⟨size', i', rfl, ?_⟩
      rw [h2, hnew, hi1, drop_cons_getD ws i.toNat 0 hc, List.flatMap_cons, List.length_append]; omega
    · have hcd : decide (i < ws.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff ws hws i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨size, i, rfl, ?_⟩
      rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl

/-- **`words_size` is the length of the canonical bytes**, for every type. -/
theorem words_size_spec (tag : UInt8) (ws : Array UInt64) (hws : ws.size < 2 ^ 32) (fuel : Nat)
    (hf : ws.size + 11 ≤ fuel) :
    ∃ n, words_size ws fuel = some n ∧ n.toNat = (encWords tag ws.toList).length := by
  obtain ⟨r1, e1, h1⟩ := enc_size_spec ws.size.toUInt32.toUInt64 fuel (by omega)
  rw [← encV_length] at h1
  have t1 := encV_le ws.size.toUInt32.toUInt64
  have h2' : ENC_HEAD.toUInt64.toNat = 2 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have hS : (ENC_HEAD.toUInt64 + r1).toNat = 2 + (encV ws.size.toUInt32.toUInt64).length := by
    rw [UInt64.toNat_add, h2']; omega
  obtain ⟨n, i', e2, h2⟩ := wsize_loop ws fuel _ 0 (by simp) hws (by rw [hS, h00]; omega) (by rw [h00]; omega)
  unfold words_size
  simp only [e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n, rfl, ?_⟩
  rw [h2, hS, h00, List.drop_zero, encWords_length, ← cnt_eq ws hws]

theorem wput_loop (ws : Array UInt64) (fuel : Nat) :
    ∀ (dst : Array UInt8) (at_ i : UInt32), i.toNat ≤ ws.size → ws.size < 2 ^ 32 →
    at_.toNat + ((ws.toList.drop i.toNat).flatMap encV).length ≤ dst.size → dst.size < 2 ^ 32 →
    (ws.size - i.toNat) + 10 < fuel →
    ∃ dst' at' i', words_put.loop1 dst ws at_ i fuel = some (dst', at', i') ∧
      at'.toNat = at_.toNat + ((ws.toList.drop i.toNat).flatMap encV).length ∧
      Wrote dst dst' at_.toNat ((ws.toList.drop i.toNat).flatMap encV) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro dst at_ i hi hws hfit hs hf
    unfold words_put.loop1
    by_cases hc : i.toNat < ws.size
    · have hcd : decide (i < ws.size.toUInt32) = true := decide_eq_true ((lt_size_iff ws hws i).mpr hc)
      have hi1 := toNat_succ i (by omega)
      rw [drop_cons_getD ws i.toNat 0 hc, List.flatMap_cons, List.length_append] at hfit ⊢
      obtain ⟨nx, d1, e1, hnx, w1⟩ := enc_put_wrote dst hs at_ (ws.getD i.toNat 0) (by omega) fuel (by omega)
      obtain ⟨dst', at', i', e2, hat', w2⟩ := ih d1 nx (i + 1) (by omega) hws (by rw [w1.1, hi1]; omega)
        (by rw [w1.1]; exact hs) (by omega)
      rw [hi1] at hat' w2
      simp only [hcd, ↓reduceIte, e1, e2, Option.bind_eq_bind, Option.bind_some]
      exact ⟨dst', at', i', rfl, by omega, w1.trans w2 hnx⟩
    · have hcd : decide (i < ws.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff ws hws i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      rw [List.drop_eq_nil_of_le (by simp; omega)] at hfit ⊢
      exact ⟨dst, at_, i, rfl, rfl, Wrote.refl dst _ (by simpa using hfit)⟩

/-- **What `words_put` writes**: where they fit, exactly the canonical
bytes from position 0, and nothing after them. -/
theorem words_put_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (tag : UInt32) (ws : Array UInt64)
    (hws : ws.size < 2 ^ 32) (hfit : (encWords tag.toUInt8 ws.toList).length ≤ dst.size) (fuel : Nat)
    (hf : ws.size + 12 ≤ fuel) :
    ∃ nx dst', words_put dst tag ws fuel = some (nx, dst') ∧
      nx.toNat = (encWords tag.toUInt8 ws.toList).length ∧
      Wrote dst dst' 0 (encWords tag.toUInt8 ws.toList) := by
  rw [encWords_length, ← cnt_eq ws hws] at hfit
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h22 : (2 : UInt32).toNat = 2 := rfl
  obtain ⟨d0, e0, w0⟩ := open_put_wrote dst tag (by omega) fuel
  have s0 : d0.size = dst.size := w0.1
  obtain ⟨n1, d1, e1, hn1, w1⟩ := enc_put_wrote d0 (by omega) 2 ws.size.toUInt32.toUInt64
    (by rw [h22]; omega) fuel (by omega)
  have s1 : d1.size = dst.size := by rw [w1.1, s0]
  obtain ⟨d2, n2, i2, e2, hn2, w2⟩ := wput_loop ws fuel d1 n1 0 (by simp) hws
    (by rw [h00, List.drop_zero]; omega) (by omega) (by rw [h00]; omega)
  rw [h00, List.drop_zero] at hn2 w2
  rw [h22] at hn1 w1
  have wA := w0.trans w1 (by simp)
  have wB := wA.trans w2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  unfold words_put
  simp only [e0, e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨n2, d2, rfl, ?_, ?_⟩
  · rw [encWords_length, ← cnt_eq ws hws]; omega
  · rw [encWords, ← cnt_eq ws hws]; exact wB

/-- **`words_encode`, every outcome**: `Err(.Full)` and the destination as
it was when the canonical bytes do not fit; otherwise they are written. -/
theorem words_encode_spec (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (tag : UInt32) (ws : Array UInt64)
    (hws : ws.size < 2 ^ 32) (fuel : Nat) (hf : ws.size + 12 ≤ fuel) :
    ∃ r dst', words_encode dst tag ws fuel = some (r, dst') ∧
      ((dst.size < (encWords tag.toUInt8 ws.toList).length ∧ r = .Err .Full ∧ dst' = dst) ∨
       (∃ n, r = .Ok n ∧ n.toNat = (encWords tag.toUInt8 ws.toList).length ∧
          Wrote dst dst' 0 (encWords tag.toUInt8 ws.toList))) := by
  obtain ⟨n, e1, hn⟩ := words_size_spec tag.toUInt8 ws hws fuel (by omega)
  have hd : dst.size.toUInt32.toUInt64.toNat = dst.size := by
    rw [UInt32.toNat_toUInt64, size_toUInt32 dst hs]
  unfold words_encode
  simp only [e1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases hfull : n > dst.size.toUInt32.toUInt64
  · simp only [hfull, decide_true, ↓reduceIte, Option.bind_some]
    refine ⟨_, _, rfl, Or.inl ⟨?_, rfl, rfl⟩⟩
    have : dst.size.toUInt32.toUInt64 < n := hfull
    rw [UInt64.lt_iff_toNat_lt, hd, hn] at this; exact this
  · have hfit : (encWords tag.toUInt8 ws.toList).length ≤ dst.size := by
      have : ¬ dst.size.toUInt32.toUInt64 < n := hfull
      rw [UInt64.lt_iff_toNat_lt, hd, hn] at this; omega
    obtain ⟨nx, dst', e2, hnx, w⟩ := words_put_spec dst hs tag ws hws hfit fuel hf
    simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte, e2, Option.bind_some]
    exact ⟨_, _, rfl, Or.inr ⟨nx, rfl, hnx, w⟩⟩

theorem getV_next_le (src : Array UInt8) (hs : src.size < 2 ^ 32) (o : UInt32) :
    (getV src o).next.toNat ≤ src.size := by
  by_cases hz : (getV src o).next = 0
  · rw [hz]; exact Nat.zero_le _
  · obtain ⟨_, a1, a2⟩ := getV_canon src hs o hz
    have := a1.1; omega

/-- The loop of `words_scan`: it ends at the position after `head.value`
integers, or at 0 when one of them did not read. -/
theorem wscan_loop (src : Array UInt8) (hs : src.size < 2 ^ 32) (head : VarintValue) (fuel : Nat) :
    ∀ (at_ : UInt32) (i : UInt64), at_.toNat ≤ src.size → src.size - at_.toNat + 13 < fuel →
    ∃ i', words_scan.loop1 src head at_ i fuel = some (posV src at_ (head.value.toNat - i.toNat), i') := by
  induction fuel with
  | zero => intro _ _ _ hf; omega
  | succ fuel ih =>
    intro at_ i hle hf
    unfold words_scan.loop1
    by_cases hc : ((at_ != 0) && decide (i < head.value)) = true
    · have hc' := hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc'
      obtain ⟨hat, hlt⟩ := hc'
      have hlt' : i.toNat < head.value.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨m, hm⟩ : ∃ m, head.value.toNat - i.toNat = m + 1 := ⟨head.value.toNat - i.toNat - 1, by omega⟩
      have hi1 := toNat_succ64 i (by have := head.value.toNat_lt; omega)
      have hm' : head.value.toNat - (i + 1).toNat = m := by rw [hi1]; omega
      simp only [hc, ↓reduceIte, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some]
      rw [hm]
      show ∃ i', words_scan.loop1 src head (getV src at_).next (i + 1) fuel =
        some (posV src (getV src at_).next m, i')
      by_cases hz : (getV src at_).next = 0
      · rw [hz, posV_zero]
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        unfold words_scan.loop1
        exact ⟨i + 1, by simp⟩
      · obtain ⟨_, a1, a2⟩ := getV_canon src hs at_ hz
        have hp := encV_pos (getV src at_).value
        have hb := a1.1
        obtain ⟨i', heq⟩ := ih (getV src at_).next (i + 1) (by omega) (by omega)
        rw [hm'] at heq
        exact ⟨i', heq⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
        exists_eq_right']
      by_cases hat : at_ = 0
      · rw [hat, posV_zero]
      · have : ¬ i < head.value := by
          intro hlt
          apply hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨hat, hlt⟩
        rw [UInt64.lt_iff_toNat_lt] at this
        rw [show head.value.toNat - i.toNat = 0 by omega]; rfl

/-- **`words_scan` is total, and what it accepts is canonical**: an
accepted input is byte for byte the header, the count and the shortest
encodings of the words it holds, of a count `words_shaped` accepts. -/
theorem words_scan_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (tag : UInt32) (ht : tag.toNat < 256)
    (fuel : Nat) (hf : src.size + 15 ≤ fuel) (hsh : ∀ n, ∃ b, words_shaped tag n fuel = some b) :
    words_scan src tag fuel = some (.Err .Invalid) ∨
      ∃ n, words_scan src tag fuel = some (.Ok n) ∧ words_shaped tag n fuel = some true ∧
        src.toList = encWords tag.toUInt8 (valsAt src (getV src 2).next n.toNat) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨i', hl⟩ := wscan_loop src hs (getV src (openAt src tag)) fuel (getV src (openAt src tag)).next 0
    (getV_next_le src hs _) (by omega)
  rw [h0, Nat.sub_zero] at hl
  unfold words_scan
  simp only [enc_open_eq, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some, hl,
    Option.pure_def]
  by_cases hc : (((posV src (getV src (openAt src tag)).next (getV src (openAt src tag)).value.toNat != 0) &&
      (posV src (getV src (openAt src tag)).next (getV src (openAt src tag)).value.toNat ==
        src.size.toUInt32)) && decide ((getV src (openAt src tag)).value ≤ U32_MAX_U64)) = true
  · obtain ⟨b, hb⟩ := hsh (getV src (openAt src tag)).value.toUInt32
    simp only [hc, ↓reduceIte, hb, Option.bind_some]
    cases b with
    | false => left; rfl
    | true =>
      right
      refine ⟨_, rfl, hb, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hne, hend⟩, hmax⟩ := hc
      have hmax' : (getV src (openAt src tag)).value.toNat < 2 ^ 32 := by
        rw [UInt64.le_iff_toNat_le] at hmax
        have : U32_MAX_U64.toNat = 4294967295 := rfl
        omega
      have hnx : (getV src (openAt src tag)).next ≠ 0 := by
        intro hz; apply hne; rw [hz]; exact posV_zero src _
      obtain ⟨a0, a1, a2⟩ := getV_canon src hs _ hnx
      obtain ⟨ho, hbytes⟩ := openAt_ne_zero src hs tag ht a0
      obtain ⟨v1, v2⟩ := vals_canon src hs _ _ (getV_next_le src hs _) hne
      have hsz := size32_end src hs _ hend
      rw [ho] at a1 a2 v1 v2 hsz hmax' ⊢
      have h22 : (2 : UInt32).toNat = 2 := rfl
      rw [h22] at a1 a2
      have hn : (getV src 2).value.toUInt32.toNat = (getV src 2).value.toNat := by
        rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt hmax'
      rw [hn]
      have hcnt : UInt64.ofNat (valsAt src (getV src 2).next (getV src 2).value.toNat).length =
          (getV src 2).value := by
        rw [valsAt_length]; exact UInt64.ofNat_toNat
      apply toList_of_At
      · unfold encWords
        rw [hcnt, At_append, At_append]
        refine ⟨⟨hbytes, a1⟩, At_pos v1 (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)⟩
      · rw [encWords_length, hcnt]; omega
  · left
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_some]

/-- **`words_scan` accepts every canonical encoding** of a count
`words_shaped` accepts, and reads back the words. -/
theorem words_scan_encoded (src : Array UInt8) (hs : src.size < 2 ^ 32) (tag : UInt32) (ht : tag.toNat < 256)
    (ws : Array UInt64) (hsrc : src.toList = encWords tag.toUInt8 ws.toList) (fuel : Nat)
    (hf : src.size + 15 ≤ fuel) (hshaped : words_shaped tag ws.size.toUInt32 fuel = some true) :
    words_scan src tag fuel = some (.Ok ws.size.toUInt32) ∧
      valsAt src (getV src 2).next ws.size = ws.toList := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h22 : (2 : UInt32).toNat = 2 := rfl
  have hAt := At_of_toList src _ hsrc
  have hsize : src.size = (encWords tag.toUInt8 ws.toList).length := by rw [← hsrc, Array.length_toList]
  rw [encWords_length] at hsize
  unfold encWords at hAt
  rw [At_append, At_append] at hAt
  obtain ⟨⟨hA0, hA1⟩, hA2⟩ := hAt
  simp only [Array.length_toList] at hA1 hA2 hsize
  have hvb := vals_bytes ws.toList
  rw [Array.length_toList] at hvb
  have hws : ws.size < 2 ^ 32 := by omega
  have ho := openAt_at src hs tag ht hA0
  have p1 := encV_pos (UInt64.ofNat ws.size)
  obtain ⟨n1, g1, hn1⟩ := getV_at src hs 2 (by decide) (UInt64.ofNat ws.size) (At_pos hA1 (by simp [h22]))
  have hn1' : n1 ≠ 0 := fun hh => by rw [hh, h00] at hn1; omega
  have hvn : (UInt64.ofNat ws.size).toNat = ws.size := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨v1, v2⟩ := vals_at src hs ws.toList n1 hn1' (At_pos hA2 (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega))
  rw [Array.length_toList] at v1 v2
  obtain ⟨i', hl⟩ := wscan_loop src hs (getV src (openAt src tag)) fuel (getV src (openAt src tag)).next 0
    (getV_next_le src hs _) (by omega)
  rw [h0, Nat.sub_zero, ho, g1] at hl
  simp only [hvn] at hl
  have hend : posV src n1 ws.size = src.size.toUInt32 := by
    apply UInt32.toNat.inj
    rw [v2, size_toUInt32 src hs]; omega
  have hne : posV src n1 ws.size ≠ 0 := by
    intro hz; rw [hz, h00] at v2; omega
  have h32 : (UInt64.ofNat ws.size).toUInt32 = ws.size.toUInt32 := by
    apply UInt32.toNat.inj
    rw [UInt64.toNat_toUInt32, hvn, ofNat32_toNat _ hws]; exact Nat.mod_eq_of_lt hws
  have hmax : decide (UInt64.ofNat ws.size ≤ U32_MAX_U64) = true := by
    apply decide_eq_true
    rw [UInt64.le_iff_toNat_le, hvn]
    have : U32_MAX_U64.toNat = 4294967295 := rfl
    omega
  refine ⟨?_, by rw [g1]; exact v1⟩
  unfold words_scan
  simp only [enc_open_eq, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some, ho, g1, hl,
    Option.pure_def, hmax, h32, hshaped]
  rw [if_pos (by rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨hne, hend⟩, rfl⟩)]
  rfl

theorem wfill_loop (src : Array UInt8) (fuel : Nat) :
    ∀ (state : Array UInt64) (at_ i : UInt32), state.size < 2 ^ 32 → (state.size - i.toNat) + 11 < fuel →
    ∃ state' at' i', words_fill.loop1 state src at_ i fuel = some (state', at', i') ∧
      state'.size = state.size ∧
      ∀ k, state'.getD k 0 = if i.toNat ≤ k ∧ k < state.size
        then (valsAt src at_ (state.size - i.toNat)).getD (k - i.toNat) 0 else state.getD k 0 := by
  induction fuel with
  | zero => intro _ _ _ _ hf; omega
  | succ fuel ih =>
    intro state at_ i hst hf
    unfold words_fill.loop1
    by_cases hc : i.toNat < state.size
    · have hcd : decide (i < state.size.toUInt32) = true := decide_eq_true ((lt_size_iff state hst i).mpr hc)
      have hi1 := toNat_succ i (by omega)
      obtain ⟨m, hm⟩ : ∃ m, state.size - i.toNat = m + 1 := ⟨state.size - i.toNat - 1, by omega⟩
      simp only [hcd, ↓reduceIte, enc_get_eq src _ fuel (by omega), Option.bind_eq_bind, Option.bind_some]
      obtain ⟨state', at', i', heq, hsz, hread⟩ := ih (state.setIfInBounds i.toNat (getV src at_).value)
        (getV src at_).next (i + 1) (by rw [Array.size_setIfInBounds]; exact hst)
        (by rw [Array.size_setIfInBounds]; omega)
      refine ⟨state', at', i', heq, by rw [hsz, Array.size_setIfInBounds], fun k => ?_⟩
      rw [hread k, getD_set, Array.size_setIfInBounds, hi1, hm, show state.size - (i.toNat + 1) = m by omega]
      simp only [valsAt]
      by_cases hk : i.toNat + 1 ≤ k ∧ k < state.size
      · rw [if_pos hk, if_pos (by omega), show k - i.toNat = (k - (i.toNat + 1)) + 1 by omega,
          List.getD_cons_succ]
      · rw [if_neg hk]
        by_cases hki : i.toNat = k ∧ i.toNat < state.size
        · rw [if_pos hki, if_pos (by omega), ← hki.1, Nat.sub_self, List.getD_cons_zero]
        · rw [if_neg hki, if_neg (by omega)]
    · have hcd : decide (i < state.size.toUInt32) = false :=
        decide_eq_false (fun h => hc ((lt_size_iff state hst i).mp h))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      exact ⟨state, at_, i, rfl, rfl, fun k => by rw [if_neg (by omega)]⟩

/-- **What `words_fill` stores**: the `len(state)` integers after the
count, in order. -/
theorem words_fill_spec (src : Array UInt8) (state : Array UInt64) (hst : state.size < 2 ^ 32) (fuel : Nat)
    (hf : state.size + 12 ≤ fuel) :
    ∃ state', words_fill state src fuel = some ((), state') ∧
      state'.toList = valsAt src (getV src 2).next state.size := by
  have h00 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨state', at', i', heq, hsz, hread⟩ := wfill_loop src fuel state (getV src 2).next 0 hst
    (by rw [h00]; omega)
  have heq' : words_fill.loop1 state src (getV src ENC_HEAD).next 0 fuel = some (state', at', i') := heq
  unfold words_fill
  simp only [enc_get_eq src _ fuel (by omega), heq', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨state', rfl, ?_⟩
  have hl := valsAt_length src state.size (getV src 2).next
  have := prefix_toList state state' 0 (valsAt src (getV src 2).next state.size)
    (fun k => (valsAt src (getV src 2).next state.size).getD k 0) hsz (by omega)
    (fun k hk => list_getD_some _ _ k hk) (fun k => by
      rw [hread k, h00, hl]
      by_cases hk : k < state.size
      · rw [if_pos (by omega), if_pos hk]; rfl
      · rw [if_neg (by omega), if_neg hk])
  rw [this, hl, List.drop_eq_nil_of_le (by simp), List.append_nil]

/-- **`words_decode`, every outcome**, given what the scan returned: its
error with the storage as it was; `Err(.ShapeMismatch)` with the storage as
it was when the count is not `len(state)`; otherwise the count, and the
storage holds the words. -/
theorem words_decode_spec (state : Array UInt64) (src : Array UInt8) (tag : UInt32)
    (hst : state.size < 2 ^ 32) (fuel : Nat) (hf : state.size + 12 ≤ fuel) (r0 : Result_u32_Error)
    (hscan : words_scan src tag fuel = some r0) :
    (∀ e, r0 = .Err e → words_decode state src tag fuel = some (.Err e, state)) ∧
    (∀ n, r0 = .Ok n → n.toNat ≠ state.size →
      words_decode state src tag fuel = some (.Err .ShapeMismatch, state)) ∧
    (∀ n, r0 = .Ok n → n.toNat = state.size → ∃ state',
      words_decode state src tag fuel = some (.Ok n, state') ∧
      state'.toList = valsAt src (getV src 2).next state.size) := by
  unfold words_decode
  simp only [hscan, Option.bind_eq_bind, Option.bind_some]
  refine ⟨fun e he => by subst he; rfl, fun n hn hne => ?_, fun n hn heq => ?_⟩
  · subst hn
    have hb : (n != state.size.toUInt32) = true := by
      rw [bne_iff_ne]; intro hh; apply hne; rw [hh, size_toUInt32 state hst]
    simp only [hb, ↓reduceIte, Option.pure_def, Option.bind_some]
  · subst hn
    have hb : (n != state.size.toUInt32) = false := by
      rw [bne_eq_false_iff_eq]; apply UInt32.toNat.inj; rw [size_toUInt32 state hst]; exact heq
    obtain ⟨state', e1, h1⟩ := words_fill_spec src state hst fuel hf
    simp only [hb, Bool.false_eq_true, ↓reduceIte, e1, Option.pure_def, Option.bind_some]
    exact ⟨state', rfl, h1⟩

/-- **The word-vector round trip through the extracted functions.** For a
type byte, an array whose length `words_shaped` accepts and a destination
that holds its encoding, `words_encode` returns the length `n`, and
`words_decode` of exactly the `n` bytes written, into storage of the same
length, returns the count and stores the array. -/
theorem words_encode_decode (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (tag : UInt32)
    (ht : tag.toNat < 256) (ws : Array UInt64) (hws : ws.size < 2 ^ 32)
    (hfit : (encWords tag.toUInt8 ws.toList).length ≤ dst.size) (state2 : Array UInt64)
    (h2 : state2.size = ws.size) (fuel : Nat) (hf : dst.size + ws.size + 15 ≤ fuel)
    (hshaped : words_shaped tag ws.size.toUInt32 fuel = some true) :
    ∃ n dst', words_encode dst tag ws fuel = some (.Ok n, dst') ∧
      n.toNat = (encWords tag.toUInt8 ws.toList).length ∧
      words_decode state2 (dst'.extract 0 n.toNat) tag fuel = some (.Ok ws.size.toUInt32, ws) := by
  obtain ⟨r, dst', heq, hcases⟩ := words_encode_spec dst hs tag ws hws fuel (by omega)
  rcases hcases with ⟨hbad, _⟩ | ⟨n, hr, hn, hw⟩
  · omega
  · have hsrc := extract_of_wrote dst dst' _ hw
    rw [← hn] at hsrc
    have hsz : (dst'.extract 0 n.toNat).size ≤ dst.size := by rw [Array.size_extract, hw.1]; omega
    obtain ⟨hscan, hvals⟩ := words_scan_encoded (dst'.extract 0 n.toNat) (by omega) tag ht ws hsrc fuel
      (by omega) hshaped
    obtain ⟨_, _, hok⟩ := words_decode_spec state2 (dst'.extract 0 n.toNat) tag (by omega) fuel (by omega) _
      hscan
    obtain ⟨state', hdec, hlist⟩ := hok _ rfl (by rw [ofNat32_toNat _ hws, h2])
    refine ⟨n, dst', by rw [heq, hr], hn, ?_⟩
    rw [hdec]
    rw [h2, hvals] at hlist
    rw [Array.toList_inj.mp hlist]

/-! ## The three counters -/

theorem bind_pair {α β : Type} (x : Option (α × β)) :
    (x >>= fun p => match p with | (a, b) => pure (a, b)) = x := by
  cases x with
  | none => rfl
  | some p => rfl

theorem gcounter_encoded_size_eq (state : Array UInt64) (fuel : Nat) :
    gcounter_encoded_size state fuel = words_size state fuel := by
  unfold gcounter_encoded_size
  cases words_size state fuel <;> rfl

theorem gcounter_encode_eq (dst : Array UInt8) (state : Array UInt64) (fuel : Nat) :
    gcounter_encode dst state fuel = words_encode dst ENC_GCOUNTER state fuel := by
  unfold gcounter_encode; exact bind_pair _

theorem gcounter_decode_eq (state : Array UInt64) (src : Array UInt8) (fuel : Nat) :
    gcounter_decode state src fuel = words_decode state src ENC_GCOUNTER fuel := by
  unfold gcounter_decode; exact bind_pair _

theorem pncounter_decode_eq (state : Array UInt64) (src : Array UInt8) (fuel : Nat) :
    pncounter_decode state src fuel = words_decode state src ENC_PNCOUNTER fuel := by
  unfold pncounter_decode; exact bind_pair _

theorem bcounter_decode_eq (state : Array UInt64) (src : Array UInt8) (fuel : Nat) :
    bcounter_decode state src fuel = words_decode state src ENC_BCOUNTER fuel := by
  unfold bcounter_decode; exact bind_pair _

/-- A PN-Counter array of a length `words_shaped` accepts is encoded as a
word vector; another length is `Err(.ShapeMismatch)` with the destination
as it was. -/
theorem pncounter_encode_eq (dst : Array UInt8) (state : Array UInt64) (fuel : Nat) (b : Bool)
    (hsh : words_shaped ENC_PNCOUNTER state.size.toUInt32 fuel = some b) :
    pncounter_encode dst state fuel =
      if b then words_encode dst ENC_PNCOUNTER state fuel else some (.Err .ShapeMismatch, dst) := by
  unfold pncounter_encode
  simp only [hsh, Option.bind_eq_bind, Option.bind_some]
  cases b with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    cases words_encode dst ENC_PNCOUNTER state fuel <;> rfl

theorem bcounter_encode_eq (dst : Array UInt8) (state : Array UInt64) (fuel : Nat) (b : Bool)
    (hsh : words_shaped ENC_BCOUNTER state.size.toUInt32 fuel = some b) :
    bcounter_encode dst state fuel =
      if b then words_encode dst ENC_BCOUNTER state fuel else some (.Err .ShapeMismatch, dst) := by
  unfold bcounter_encode
  simp only [hsh, Option.bind_eq_bind, Option.bind_some]
  cases b with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    cases words_encode dst ENC_BCOUNTER state fuel <;> rfl

/-- Every length is a G-Counter's. -/
theorem shaped_gcounter (n : UInt32) (fuel : Nat) : words_shaped ENC_GCOUNTER n fuel = some true := rfl

/-- A PN-Counter has an even number of words. -/
theorem shaped_pncounter (n : UInt32) (fuel : Nat) :
    words_shaped ENC_PNCOUNTER n fuel = some (n % 2 == 0) := rfl

theorem shape_loop_total (words : UInt32) (fuel : Nat) : ∀ (n : UInt32), n.toNat ≤ 65536 →
    65537 - n.toNat < fuel → ∃ r, bcounter_shape.loop1 words n fuel = some r := by
  induction fuel with
  | zero => intro _ _ hf; omega
  | succ fuel ih =>
    intro n hn hf
    unfold bcounter_shape.loop1
    by_cases hc : n.toUInt64 * (n.toUInt64 + 1) < words.toUInt64
    · simp only [hc, decide_true, ↓reduceIte]
      have hlt : n.toNat < 65536 := by
        apply Nat.lt_of_le_of_ne hn
        intro heq
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mul, UInt64.toNat_add, UInt32.toNat_toUInt64,
          UInt32.toNat_toUInt64, heq] at hc
        have := words.toNat_lt
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1] at hc
        omega
      exact ih (n + 1) (by rw [toNat_succ n (by omega)]; omega) (by rw [toNat_succ n (by omega)]; omega)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨n, rfl⟩

/-- `words_shaped` returns for every type and count. -/
theorem words_shaped_total (tag n : UInt32) (fuel : Nat) (hf : 65538 ≤ fuel) :
    ∃ b, words_shaped tag n fuel = some b := by
  unfold words_shaped
  by_cases h1 : (tag == ENC_PNCOUNTER) = true
  · simp only [h1, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl⟩
  · by_cases h2 : (tag == ENC_BCOUNTER) = true
    · obtain ⟨r, hr⟩ := shape_loop_total n fuel 0 (by decide) (by show 65537 - 0 < fuel; omega)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, bcounter_shape, hr, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
      exact ⟨_, rfl⟩
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
      exact ⟨_, rfl⟩

end Oak.Stdlib.Crdt.CodecRefinement
