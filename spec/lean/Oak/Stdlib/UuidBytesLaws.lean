import Std.Tactic.BVDecide
import Oak.Stdlib.UuidLaws

/-!
# Oak.Stdlib.UuidBytesLaws — order, equality and the exact bytes of a value

Laws of the extracted `uuid` package (`Oak/Stdlib/UuidExtracted.lean`,
generated from `stdlib/uuid.oak`) that `UuidLaws.lean` does not state.

* `uuid_compare` on every pair of operands, of any lengths below 2^32
  (`uuid_compare_eq`): a shorter operand sorts first, and operands of one
  length are ordered by their first differing byte (`cmpFrom`). So the
  result is `0` exactly for equal operands (`uuid_compare_eq_zero_iff`),
  `-1` exactly when the first difference is smaller on the left
  (`uuid_compare_lt_iff`), swapping the operands negates it
  (`uuid_compare_swap`) and `-1` is transitive (`uuid_compare_trans`): a
  strict total order, the bytewise one on sixteen-byte values.
* `uuid_equal` is equality of two sixteen-byte operands and `false` for any
  other length (`uuid_equal_eq`, `uuid_equal_other`), and agrees with
  `uuid_compare` (`uuid_equal_iff_compare`).
* `uuid_is_nil` and `uuid_is_max` (`uuid_is_nil_iff`, `uuid_is_max_iff`).
* The bytes of generated values, RFC 9562 sections 5.4 and 5.7:
  `uuid_v4_from_bytes_bytes` (the caller's sixteen bytes with the version
  nibble of byte 6 set to 4 and the top two bits of byte 8 set to 10, every
  other bit kept) and `uuid_v7_from_bytes_bytes` (the 48-bit timestamp
  big-endian in bytes 0..5, version 7, the caller's 74 random bits, the
  variant), for every input.
  https://datatracker.ietf.org/doc/html/rfc9562#section-5.4
  https://datatracker.ietf.org/doc/html/rfc9562#section-5.7

* `exhausted_wf_iff`: on the states a monotonic generator reaches, the
  CounterOverflow refusal is the single state at timestamp `2^48 - 1` with
  counter `2^42 - 1`.

Lengths are stated below 2^32 because an Oak length is a `u32`; the
extraction reads `Array.size` through `toUInt32`.
-/

namespace Oak.Stdlib.Uuid

set_option maxRecDepth 65536

/-! ## `uuid_compare` is the bytewise order -/

/-- The order of `r` bytes of `a` and `b` from index `k`: decided by the
first position where they differ. -/
def cmpFrom (a b : Array UInt8) (k : Nat) : Nat → Int32
  | 0 => 0
  | r + 1 =>
    if a.getD k 0 < b.getD k 0 then -1
    else if b.getD k 0 < a.getD k 0 then 1
    else cmpFrom a b (k + 1) r

theorem size_toUInt32_toNat (a : Array UInt8) (h : a.size < 4294967296) : a.size.toUInt32.toNat = a.size := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem getD_ext (a b : Array UInt8) (hs : a.size = b.size) (h : ∀ t, t < a.size → a.getD t 0 = b.getD t 0) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  simpa [Array.getD, h1, h2] using this

theorem u8_lt_or_gt_of_ne (x y : UInt8) (h : x ≠ y) : x < y ∨ y < x := by
  bv_decide (config := { timeout := 120 })

theorem u8_not_lt_self (x : UInt8) : ¬ x < x := by
  bv_decide (config := { timeout := 120 })

theorem u8_lt_asymm (x y : UInt8) (h : x < y) : ¬ y < x := by
  bv_decide (config := { timeout := 120 })

theorem u8_lt_trans (x y z : UInt8) (h1 : x < y) (h2 : y < z) : x < z := by
  bv_decide (config := { timeout := 120 })

/-- One turn of the loop of `uuid_compare`, as extracted. -/
theorem compare_loop_step (a b : Array UInt8) (res : Int32) (i : UInt32) (f : Nat) :
    uuid_compare.loop1 a b res i (f + 1) =
      (if ((decide (i < (a.size.toUInt32))) && (res == (0 : Int32))) then do
        let result ← (if ((a.getD i.toNat (0 : UInt8)) != (b.getD i.toNat (0 : UInt8))) then (do
            let result := (if (decide ((a.getD i.toNat (0 : UInt8)) < (b.getD i.toNat (0 : UInt8)))) then ((0 : Int32) - (1 : Int32)) else (1 : Int32))
            pure result)
          else (do
            pure res))
        let i := (i + (1 : UInt32))
        uuid_compare.loop1 a b result i f
      else pure (res, i)) := rfl

/-- Once the result is decided the loop stops. -/
theorem compare_loop_done (a b : Array UInt8) (res : Int32) (i : UInt32) (f : Nat) (h : res ≠ 0) :
    uuid_compare.loop1 a b res i (f + 1) = some (res, i) := by
  have h' : (res == (0 : Int32)) = false := by simpa using h
  simp [compare_loop_step, h']

theorem compare_loop (a b : Array UInt8) (hs : a.size < 4294967296) :
    ∀ (r : Nat) (i : UInt32) (fuel : Nat), i.toNat + r = a.size → r < fuel →
      ∃ j, uuid_compare.loop1 a b 0 i fuel = some (cmpFrom a b i.toNat r, j) := by
  intro r
  induction r with
  | zero =>
    intro i fuel hi hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hlt : ¬ (i < a.size.toUInt32) := by
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32_toNat a hs]; omega
    exact ⟨i, by simp [compare_loop_step, hlt, cmpFrom]⟩
  | succ r ih =>
    intro i fuel hi hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
    have hlt : i < a.size.toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32_toNat a hs]; omega
    have hnext : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt32.toNat_add]; simp; omega
    rw [compare_loop_step]
    by_cases hne : a.getD i.toNat 0 = b.getD i.toNat 0
    · obtain ⟨j, hj⟩ := ih (i + 1) (f' + 1) (by rw [hnext]; omega) (by omega)
      refine ⟨j, ?_⟩
      simp [hlt, hne, hj, hnext, cmpFrom]
    · rcases u8_lt_or_gt_of_ne _ _ hne with hl | hg
      · refine ⟨i + 1, ?_⟩
        simp only [hlt, decide_true, Bool.and_self, beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, hne,
          not_false_eq_true, hl, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        rw [compare_loop_done a b _ _ f' (by decide), cmpFrom, if_pos hl]
        rfl
      · refine ⟨i + 1, ?_⟩
        have hnl := u8_lt_asymm _ _ hg
        simp only [hlt, decide_true, Bool.and_self, beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, hne,
          not_false_eq_true, hnl, decide_false, Bool.false_eq_true, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        rw [compare_loop_done a b _ _ f' (by decide), cmpFrom, if_neg hnl, if_pos hg]

theorem cmpFrom_cases (a b : Array UInt8) : ∀ (r k : Nat),
    cmpFrom a b k r = -1 ∨ cmpFrom a b k r = 0 ∨ cmpFrom a b k r = 1 := by
  intro r
  induction r with
  | zero => intro k; exact Or.inr (Or.inl rfl)
  | succ r ih =>
    intro k
    rw [cmpFrom]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inr rfl)
      · exact ih (k + 1)

/-- `0`: the `r` bytes are equal. -/
theorem cmpFrom_eq_zero_iff (a b : Array UInt8) : ∀ (r k : Nat),
    cmpFrom a b k r = 0 ↔ ∀ t, t < r → a.getD (k + t) 0 = b.getD (k + t) 0 := by
  intro r
  induction r with
  | zero => intro k; simp [cmpFrom]
  | succ r ih =>
    intro k
    rw [cmpFrom]
    constructor
    · intro h
      split at h
      · exact absurd h (by decide)
      · split at h
        · exact absurd h (by decide)
        · rename_i h1 h2
          have he : a.getD k 0 = b.getD k 0 := by
            apply Classical.byContradiction; intro hne
            rcases u8_lt_or_gt_of_ne _ _ hne with c | c
            · exact h1 c
            · exact h2 c
          intro t ht
          cases t with
          | zero => simpa using he
          | succ t =>
            have := (ih (k + 1)).mp h t (by omega)
            rw [show k + (t + 1) = k + 1 + t by omega]; exact this
    · intro h
      have he : a.getD k 0 = b.getD k 0 := by simpa using h 0 (by omega)
      rw [he, if_neg (u8_not_lt_self _), if_neg (u8_not_lt_self _)]
      apply (ih (k + 1)).mpr
      intro t ht
      have := h (t + 1) (by omega)
      rw [show k + 1 + t = k + (t + 1) by omega]; exact this

/-- `-1`: at the first position where the bytes differ, the left one is smaller. -/
theorem cmpFrom_eq_neg_one_iff (a b : Array UInt8) : ∀ (r k : Nat),
    cmpFrom a b k r = -1 ↔
      ∃ j, j < r ∧ (∀ t, t < j → a.getD (k + t) 0 = b.getD (k + t) 0) ∧ a.getD (k + j) 0 < b.getD (k + j) 0 := by
  intro r
  induction r with
  | zero => intro k; simp [cmpFrom]
  | succ r ih =>
    intro k
    rw [cmpFrom]
    constructor
    · intro h
      split at h
      · rename_i h1
        exact ⟨0, by omega, fun t ht => absurd ht (by omega), by simpa using h1⟩
      · split at h
        · exact absurd h (by decide)
        · rename_i h1 h2
          have he : a.getD k 0 = b.getD k 0 := by
            apply Classical.byContradiction; intro hne
            rcases u8_lt_or_gt_of_ne _ _ hne with c | c
            · exact h1 c
            · exact h2 c
          obtain ⟨j, hj, hpre, hlt⟩ := (ih (k + 1)).mp h
          refine ⟨j + 1, by omega, ?_, ?_⟩
          · intro t ht
            cases t with
            | zero => simpa using he
            | succ t =>
              have := hpre t (by omega)
              rw [show k + (t + 1) = k + 1 + t by omega]; exact this
          · rw [show k + (j + 1) = k + 1 + j by omega]; exact hlt
    · rintro ⟨j, hj, hpre, hlt⟩
      cases j with
      | zero => rw [if_pos (by simpa using hlt)]
      | succ j =>
        have he : a.getD k 0 = b.getD k 0 := by simpa using hpre 0 (by omega)
        rw [he, if_neg (u8_not_lt_self _), if_neg (u8_not_lt_self _)]
        apply (ih (k + 1)).mpr
        refine ⟨j, by omega, ?_, ?_⟩
        · intro t ht
          have := hpre (t + 1) (by omega)
          rw [show k + 1 + t = k + (t + 1) by omega]; exact this
        · rw [show k + 1 + j = k + (j + 1) by omega]; exact hlt

/-- Swapping the operands negates the result. -/
theorem cmpFrom_swap (a b : Array UInt8) : ∀ (r k : Nat), cmpFrom b a k r = -cmpFrom a b k r := by
  intro r
  induction r with
  | zero => intro k; show (0 : Int32) = -0; decide
  | succ r ih =>
    intro k
    rw [cmpFrom, cmpFrom]
    by_cases h1 : a.getD k 0 < b.getD k 0
    · rw [if_neg (u8_lt_asymm _ _ h1), if_pos h1, if_pos h1]; decide
    · by_cases h2 : b.getD k 0 < a.getD k 0
      · rw [if_pos h2, if_neg h1, if_pos h2]
      · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]; exact ih (k + 1)

/-- `1`: at the first position where the bytes differ, the left one is greater. -/
theorem cmpFrom_eq_one_iff (a b : Array UInt8) (r k : Nat) :
    cmpFrom a b k r = 1 ↔
      ∃ j, j < r ∧ (∀ t, t < j → a.getD (k + t) 0 = b.getD (k + t) 0) ∧ b.getD (k + j) 0 < a.getD (k + j) 0 := by
  have hswap := cmpFrom_swap a b r k
  have hiff := cmpFrom_eq_neg_one_iff b a r k
  constructor
  · intro h
    rw [h] at hswap
    obtain ⟨j, hj, hpre, hlt⟩ := hiff.mp (by rw [hswap])
    exact ⟨j, hj, fun t ht => (hpre t ht).symm, hlt⟩
  · rintro ⟨j, hj, hpre, hlt⟩
    have hb := hiff.mpr ⟨j, hj, fun t ht => (hpre t ht).symm, hlt⟩
    rw [hb] at hswap
    rcases cmpFrom_cases a b r k with c | c | c
    · rw [c] at hswap; exact absurd hswap (by decide)
    · rw [c] at hswap; exact absurd hswap (by decide)
    · exact c

/-- What `uuid_compare` returns, for every pair of operands: a shorter
operand sorts first; operands of one length are ordered by their first
differing byte. -/
theorem uuid_compare_eq (a b : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296) (hb : b.size < 4294967296)
    (hf : a.size < fuel) :
    uuid_compare a b fuel =
      some (if a.size < b.size then -1 else if b.size < a.size then 1 else cmpFrom a b 0 a.size) := by
  unfold uuid_compare
  by_cases hsz : a.size = b.size
  · obtain ⟨j, hj⟩ := compare_loop a b ha a.size 0 fuel (by simp) hf
    have hj' : uuid_compare.loop1 a b 0 0 fuel = some (cmpFrom a b 0 a.size, j) := by simpa using hj
    have hbeq : (a.size.toUInt32 != b.size.toUInt32) = false := by rw [hsz]; simp
    rw [if_neg (show ¬ a.size < b.size by omega), if_neg (show ¬ b.size < a.size by omega)]
    simp only [hbeq, hj', Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  · have hne : a.size.toUInt32 ≠ b.size.toUInt32 := by
      intro h
      have := congrArg UInt32.toNat h
      rw [size_toUInt32_toNat a ha, size_toUInt32_toNat b hb] at this
      exact hsz this
    have hlt : a.size.toUInt32 < b.size.toUInt32 ↔ a.size < b.size := by
      rw [UInt32.lt_iff_toNat_lt, size_toUInt32_toNat a ha, size_toUInt32_toNat b hb]
    by_cases hl : a.size < b.size
    · simp [hne, hlt.mpr hl, hl]
    · have hg : b.size < a.size := by omega
      have hnl : ¬ a.size.toUInt32 < b.size.toUInt32 := fun h => hl (hlt.mp h)
      simp [hne, hnl, hl, hg]

/-- `uuid_compare` answers `0` exactly for equal operands. -/
theorem uuid_compare_eq_zero_iff (a b : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296)
    (hb : b.size < 4294967296) (hf : a.size < fuel) :
    uuid_compare a b fuel = some 0 ↔ a = b := by
  rw [uuid_compare_eq a b fuel ha hb hf]
  constructor
  · intro h
    simp only [Option.some.injEq] at h
    split at h
    · exact absurd h (by decide)
    · split at h
      · exact absurd h (by decide)
      · have hs : a.size = b.size := by omega
        exact getD_ext a b hs (fun t ht => by simpa using (cmpFrom_eq_zero_iff a b a.size 0).mp h t ht)
  · rintro rfl
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq]
    exact (cmpFrom_eq_zero_iff a a a.size 0).mpr (fun _ _ => rfl)

/-- On operands of one length (two UUIDs), `uuid_compare` answers `-1`
exactly when the left operand is smaller at the first byte where the two
differ: the bytewise order. -/
theorem uuid_compare_lt_iff (a b : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296) (hs : a.size = b.size)
    (hf : a.size < fuel) :
    uuid_compare a b fuel = some (-1) ↔
      ∃ j, j < a.size ∧ (∀ t, t < j → a.getD t 0 = b.getD t 0) ∧ a.getD j 0 < b.getD j 0 := by
  rw [uuid_compare_eq a b fuel ha (hs ▸ ha) hf]
  simp only [hs, Nat.lt_irrefl, ↓reduceIte, Option.some.injEq]
  rw [← hs, cmpFrom_eq_neg_one_iff]
  simp

/-- The mirror image: `1` exactly when the left operand is greater at the
first differing byte. -/
theorem uuid_compare_gt_iff (a b : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296) (hs : a.size = b.size)
    (hf : a.size < fuel) :
    uuid_compare a b fuel = some 1 ↔
      ∃ j, j < a.size ∧ (∀ t, t < j → a.getD t 0 = b.getD t 0) ∧ b.getD j 0 < a.getD j 0 := by
  rw [uuid_compare_eq a b fuel ha (hs ▸ ha) hf]
  simp only [hs, Nat.lt_irrefl, ↓reduceIte, Option.some.injEq]
  rw [← hs, cmpFrom_eq_one_iff]
  simp

/-- The result is always one of `-1`, `0`, `1`. -/
theorem uuid_compare_cases (a b : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296) (hb : b.size < 4294967296)
    (hf : a.size < fuel) :
    uuid_compare a b fuel = some (-1) ∨ uuid_compare a b fuel = some 0 ∨ uuid_compare a b fuel = some 1 := by
  rw [uuid_compare_eq a b fuel ha hb hf]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · rcases cmpFrom_cases a b a.size 0 with c | c | c
      · exact Or.inl (by rw [c])
      · exact Or.inr (Or.inl (by rw [c]))
      · exact Or.inr (Or.inr (by rw [c]))

/-- Swapping the operands negates the result, for operands of any lengths. -/
theorem uuid_compare_swap (a b : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296) (hb : b.size < 4294967296)
    (hfa : a.size < fuel) (hfb : b.size < fuel) (x : Int32) (h : uuid_compare a b fuel = some x) :
    uuid_compare b a fuel = some (-x) := by
  rw [uuid_compare_eq a b fuel ha hb hfa] at h
  rw [uuid_compare_eq b a fuel hb ha hfb]
  simp only [Option.some.injEq] at h
  subst h
  by_cases h1 : a.size < b.size
  · rw [if_neg (show ¬ b.size < a.size by omega), if_pos h1, if_pos h1]; rfl
  · by_cases h2 : b.size < a.size
    · rw [if_pos h2, if_neg h1, if_pos h2]
    · have hs : a.size = b.size := by omega
      rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2, ← hs, cmpFrom_swap]

/-- `-1` is transitive, for operands of any lengths: with
`uuid_compare_eq_zero_iff`, `uuid_compare_cases` and `uuid_compare_swap`
this makes `uuid_compare` a strict total order. -/
theorem uuid_compare_trans (a b c : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296) (hb : b.size < 4294967296)
    (hc : c.size < 4294967296) (hfa : a.size < fuel) (hfb : b.size < fuel)
    (h1 : uuid_compare a b fuel = some (-1)) (h2 : uuid_compare b c fuel = some (-1)) :
    uuid_compare a c fuel = some (-1) := by
  rw [uuid_compare_eq a b fuel ha hb hfa] at h1
  rw [uuid_compare_eq b c fuel hb hc hfb] at h2
  rw [uuid_compare_eq a c fuel ha hc hfa]
  simp only [Option.some.injEq] at h1 h2
  have hab : a.size < b.size ∨ (a.size = b.size ∧ cmpFrom a b 0 a.size = -1) := by
    split at h1
    · exact Or.inl ‹_›
    · split at h1
      · exact absurd h1 (by decide)
      · exact Or.inr ⟨by omega, h1⟩
  have hbc : b.size < c.size ∨ (b.size = c.size ∧ cmpFrom b c 0 b.size = -1) := by
    split at h2
    · exact Or.inl ‹_›
    · split at h2
      · exact absurd h2 (by decide)
      · exact Or.inr ⟨by omega, h2⟩
  rcases hab with hab | ⟨hab, cab⟩
  · rw [if_pos (by rcases hbc with h | ⟨h, _⟩ <;> omega)]
  · rcases hbc with hbc | ⟨hbc, cbc⟩
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
      obtain ⟨j1, hj1, p1, l1⟩ := (cmpFrom_eq_neg_one_iff a b a.size 0).mp cab
      obtain ⟨j2, hj2, p2, l2⟩ := (cmpFrom_eq_neg_one_iff b c b.size 0).mp cbc
      refine congrArg some ((cmpFrom_eq_neg_one_iff a c a.size 0).mpr ?_)
      rcases Nat.lt_trichotomy j1 j2 with h | h | h
      · exact ⟨j1, hj1, fun t ht => (p1 t ht).trans (p2 t (by omega)), by rw [← p2 j1 h]; exact l1⟩
      · subst h
        exact ⟨j1, hj1, fun t ht => (p1 t ht).trans (p2 t ht), u8_lt_trans _ _ _ l1 l2⟩
      · exact ⟨j2, by omega, fun t ht => (p1 t (by omega)).trans (p2 t ht), by rw [p1 j2 h]; exact l2⟩

/-! ## `uuid_equal` -/

/-- Equality of `r` bytes of `a` and `b` from index `k`. -/
def eqFrom (a b : Array UInt8) (k : Nat) : Nat → Bool
  | 0 => true
  | r + 1 => (a.getD k 0 == b.getD k 0) && eqFrom a b (k + 1) r

/-- One turn of the loop of `uuid_equal`, as extracted. -/
theorem equal_loop_step (a b : Array UInt8) (same : Bool) (i : UInt32) (f : Nat) :
    uuid_equal.loop1 a b same i (f + 1) =
      (if ((decide (i < UUID_SIZE)) && same) then
        uuid_equal.loop1 a b ((a.getD i.toNat (0 : UInt8)) == (b.getD i.toNat (0 : UInt8))) (i + (1 : UInt32)) f
      else pure (same, i)) := rfl

theorem equal_loop (a b : Array UInt8) :
    ∀ (r : Nat) (i : UInt32) (fuel : Nat), i.toNat + r = 16 → r < fuel →
      ∃ j, uuid_equal.loop1 a b true i fuel = some (eqFrom a b i.toNat r, j) := by
  intro r
  induction r with
  | zero =>
    intro i fuel hi hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hlt : ¬ (i < UUID_SIZE) := by
      rw [UInt32.lt_iff_toNat_lt]; show ¬ i.toNat < 16; omega
    exact ⟨i, by simp [equal_loop_step, hlt, eqFrom]⟩
  | succ r ih =>
    intro i fuel hi hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
    have hlt : i < UUID_SIZE := by
      rw [UInt32.lt_iff_toNat_lt]; show i.toNat < 16; omega
    have hnext : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt32.toNat_add]; simp; omega
    rw [equal_loop_step]
    by_cases he : a.getD i.toNat 0 = b.getD i.toNat 0
    · obtain ⟨j, hj⟩ := ih (i + 1) (f' + 1) (by rw [hnext]; omega) (by omega)
      refine ⟨j, ?_⟩
      simp [hlt, he, hj, hnext, eqFrom]
    · refine ⟨i + 1, ?_⟩
      have hb : (a.getD i.toNat 0 == b.getD i.toNat 0) = false := by simpa using he
      rw [eqFrom, hb, equal_loop_step]
      simp [hlt]

theorem eqFrom_iff (a b : Array UInt8) : ∀ (r k : Nat),
    eqFrom a b k r = true ↔ ∀ t, t < r → a.getD (k + t) 0 = b.getD (k + t) 0 := by
  intro r
  induction r with
  | zero => intro k; simp [eqFrom]
  | succ r ih =>
    intro k
    rw [eqFrom, Bool.and_eq_true, ih (k + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ t ht
      cases t with
      | zero => simpa using h0
      | succ t =>
        have := hrest t (by omega)
        rw [show k + (t + 1) = k + 1 + t by omega]; exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rw [show k + 1 + t = k + (t + 1) by omega]; exact this

/-- `uuid_equal` on two sixteen-byte operands is equality. -/
theorem uuid_equal_eq (a b : Array UInt8) (fuel : Nat) (ha : a.size = 16) (hb : b.size = 16) (hf : 16 < fuel) :
    uuid_equal a b fuel = some (decide (a = b)) := by
  obtain ⟨j, hj⟩ := equal_loop a b 16 0 fuel (by simp) hf
  have hj' : uuid_equal.loop1 a b true 0 fuel = some (eqFrom a b 0 16, j) := by simpa using hj
  unfold uuid_equal
  simp only [ha, hb, UUID_SIZE, hj']
  have hiff : eqFrom a b 0 16 = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    rw [eqFrom_iff, decide_eq_true_iff]
    constructor
    · intro h
      exact getD_ext a b (by omega) (fun t ht => by simpa using h t (by omega))
    · rintro rfl t _; rfl
  rw [← hiff]
  rfl

/-- `uuid_equal` is `false` when either operand is not sixteen bytes, even
for two equal operands: it is equality of UUIDs, not of views. -/
theorem uuid_equal_other (a b : Array UInt8) (fuel : Nat) (ha : a.size < 4294967296) (hb : b.size < 4294967296)
    (h : a.size ≠ 16 ∨ b.size ≠ 16) :
    uuid_equal a b fuel = some false := by
  have key : ((a.size.toUInt32 != UUID_SIZE) || (b.size.toUInt32 != UUID_SIZE)) = true := by
    rw [Bool.or_eq_true]
    rcases h with h | h
    · left
      simp only [bne_iff_ne, ne_eq]
      intro he
      have := congrArg UInt32.toNat he
      rw [size_toUInt32_toNat a ha] at this
      exact h this
    · right
      simp only [bne_iff_ne, ne_eq]
      intro he
      have := congrArg UInt32.toNat he
      rw [size_toUInt32_toNat b hb] at this
      exact h this
  unfold uuid_equal
  rw [if_pos key]
  rfl

/-- On two UUIDs, `uuid_equal` is `uuid_compare` answering `0`. -/
theorem uuid_equal_iff_compare (a b : Array UInt8) (fuel : Nat) (ha : a.size = 16) (hb : b.size = 16) (hf : 16 < fuel) :
    uuid_equal a b fuel = some true ↔ uuid_compare a b fuel = some 0 := by
  rw [uuid_equal_eq a b fuel ha hb hf, uuid_compare_eq_zero_iff a b fuel (by omega) (by omega) (by omega)]
  simp

/-! ## `uuid_is_nil`, `uuid_is_max` -/

/-- The nil UUID, RFC 9562 section 5.9.
https://datatracker.ietf.org/doc/html/rfc9562#section-5.9 -/
def nilBytes : Array UInt8 := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The max UUID, RFC 9562 section 5.10.
https://datatracker.ietf.org/doc/html/rfc9562#section-5.10 -/
def maxBytes : Array UInt8 := #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

theorem size_ne_16 (src : Array UInt8) (hs : src.size < 4294967296) (h : src.size ≠ 16) :
    (src.size.toUInt32 != UUID_SIZE) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro he
  have := congrArg UInt32.toNat he
  rw [size_toUInt32_toNat src hs] at this
  exact h this

/-- `uuid_is_nil` answers `true` for the nil UUID and for nothing else, of
any length. -/
theorem uuid_is_nil_iff (src : Array UInt8) (f : Nat) (hs : src.size < 4294967296) :
    uuid_is_nil src (f + 17) = some true ↔ src = nilBytes := by
  by_cases h16 : src.size = 16
  · obtain ⟨l⟩ := src
    match l, h16 with
    | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: [], _ =>
      simp only [uuid_is_nil, UUID_SIZE, uuid_is_nil.loop1, nilBytes]
      simp
      simp only [and_assoc]
  · constructor
    · intro h
      unfold uuid_is_nil at h
      rw [if_pos (size_ne_16 src hs h16)] at h
      exact absurd h (by simp)
    · rintro rfl
      exact absurd rfl h16

/-- The fold of `uuid_is_max`: `acc` and-ed with `r` bytes from index `k`. -/
def andFrom (src : Array UInt8) (acc : UInt8) (k : Nat) : Nat → UInt8
  | 0 => acc
  | r + 1 => andFrom src (acc &&& src.getD k 0) (k + 1) r

theorem is_max_loop_step (src : Array UInt8) (acc : UInt8) (i : UInt32) (f : Nat) :
    uuid_is_max.loop1 src acc i (f + 1) =
      (if (decide (i < UUID_SIZE)) then
        uuid_is_max.loop1 src (acc &&& (src.getD i.toNat (0 : UInt8))) (i + (1 : UInt32)) f
      else pure (acc, i)) := rfl

theorem is_max_loop (src : Array UInt8) :
    ∀ (r : Nat) (acc : UInt8) (i : UInt32) (fuel : Nat), i.toNat + r = 16 → r < fuel →
      ∃ j, uuid_is_max.loop1 src acc i fuel = some (andFrom src acc i.toNat r, j) := by
  intro r
  induction r with
  | zero =>
    intro acc i fuel hi hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hlt : ¬ (i < UUID_SIZE) := by
      rw [UInt32.lt_iff_toNat_lt]; show ¬ i.toNat < 16; omega
    exact ⟨i, by simp [is_max_loop_step, hlt, andFrom]⟩
  | succ r ih =>
    intro acc i fuel hi hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    have hlt : i < UUID_SIZE := by
      rw [UInt32.lt_iff_toNat_lt]; show i.toNat < 16; omega
    have hnext : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt32.toNat_add]; simp; omega
    obtain ⟨j, hj⟩ := ih (acc &&& src.getD i.toNat 0) (i + 1) f' (by rw [hnext]; omega) (by omega)
    refine ⟨j, ?_⟩
    rw [is_max_loop_step, if_pos (by simpa using hlt), hj, hnext, andFrom]

theorem u8_and_max (x y : UInt8) : x &&& y = 255 ↔ x = 255 ∧ y = 255 := by
  constructor
  · intro h; constructor <;> bv_decide (config := { timeout := 120 })
  · rintro ⟨rfl, rfl⟩; decide

theorem andFrom_max (src : Array UInt8) : ∀ (r : Nat) (acc : UInt8) (k : Nat),
    andFrom src acc k r = 255 ↔ acc = 255 ∧ ∀ t, t < r → src.getD (k + t) 0 = 255 := by
  intro r
  induction r with
  | zero => intro acc k; simp [andFrom]
  | succ r ih =>
    intro acc k
    rw [andFrom, ih, u8_and_max]
    constructor
    · rintro ⟨⟨h0, h1⟩, hrest⟩
      refine ⟨h0, fun t ht => ?_⟩
      cases t with
      | zero => simpa using h1
      | succ t =>
        have := hrest t (by omega)
        rw [show k + (t + 1) = k + 1 + t by omega]; exact this
    · rintro ⟨h0, h⟩
      refine ⟨⟨h0, by simpa using h 0 (by omega)⟩, fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rw [show k + 1 + t = k + (t + 1) by omega]; exact this

/-- `uuid_is_max` answers `true` for the max UUID and for nothing else, of
any length. -/
theorem uuid_is_max_iff (src : Array UInt8) (fuel : Nat) (hs : src.size < 4294967296) (hf : 16 < fuel) :
    uuid_is_max src fuel = some true ↔ src = maxBytes := by
  by_cases h16 : src.size = 16
  · obtain ⟨j, hj⟩ := is_max_loop src 16 255 0 fuel (by simp) hf
    have hj' : uuid_is_max.loop1 src 255 0 fuel = some (andFrom src 255 0 16, j) := by simpa using hj
    have hne : (src.size.toUInt32 != UUID_SIZE) = false := by rw [h16]; rfl
    unfold uuid_is_max
    simp only [hne, hj', Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq, beq_iff_eq]
    rw [andFrom_max]
    constructor
    · rintro ⟨_, h⟩
      apply getD_ext src maxBytes h16
      intro t ht
      have h1 := h t (by omega)
      have h2 : ∀ u : Fin 16, maxBytes.getD u.val 0 = 255 := by decide
      rw [Nat.zero_add] at h1
      rw [h1, h2 ⟨t, by omega⟩]
    · rintro rfl
      refine ⟨rfl, fun t ht => ?_⟩
      have h2 : ∀ u : Fin 16, maxBytes.getD (0 + u.val) 0 = 255 := by decide
      exact h2 ⟨t, ht⟩
  · constructor
    · intro h
      unfold uuid_is_max at h
      rw [if_pos (size_ne_16 src hs h16)] at h
      exact absurd h (by simp)
    · rintro rfl
      exact absurd rfl h16

/-! ## The exact bytes of versions 4 and 7

RFC 9562 section 5.4: a version 4 value is 122 random bits with the version
field (the high nibble of byte 6) set to 4 and the variant field (the top
two bits of byte 8) set to 10. Section 5.7: a version 7 value is a 48-bit
big-endian Unix millisecond timestamp, the version, 12 random bits, the
variant and 62 random bits.
https://datatracker.ietf.org/doc/html/rfc9562#section-5.4
https://datatracker.ietf.org/doc/html/rfc9562#section-5.7 -/

/-- Sixteen random bytes as a version 4 value: only the version nibble and
the two variant bits are replaced. -/
def v4Bytes (r : Array UInt8) : Array UInt8 :=
  #[r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0, r.getD 5 0,
    (r.getD 6 0 &&& 15) ||| 64, r.getD 7 0,
    (r.getD 8 0 &&& 63) ||| 128, r.getD 9 0, r.getD 10 0, r.getD 11 0, r.getD 12 0, r.getD 13 0, r.getD 14 0, r.getD 15 0]

/-- A timestamp and ten random bytes as a version 7 value. -/
def v7Bytes (ms : UInt64) (r : Array UInt8) : Array UInt8 :=
  #[(ms >>> 40).toUInt8, (ms >>> 32).toUInt8, (ms >>> 24).toUInt8, (ms >>> 16).toUInt8, (ms >>> 8).toUInt8, ms.toUInt8,
    (r.getD 0 0 &&& 15) ||| 112, r.getD 1 0,
    (r.getD 2 0 &&& 63) ||| 128, r.getD 3 0, r.getD 4 0, r.getD 5 0, r.getD 6 0, r.getD 7 0, r.getD 8 0, r.getD 9 0]

theorem words_v4 (r : Array UInt8) : words (versioned (be r 0 8) 4) (varianted (be r 8 8)) = v4Bytes r := by
  simp only [words, v4Bytes, be, versioned, varianted, Nat.zero_add, Nat.reduceAdd, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

theorem words_v7 (ms : UInt64) (r : Array UInt8) :
    words (versioned ((ms <<< 16) ||| be r 0 2) 7) (varianted (be r 2 8)) = v7Bytes ms r := by
  simp only [words, v7Bytes, be, versioned, varianted, Nat.zero_add, Nat.reduceAdd, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

/-- `uuid_v4_from_bytes` writes exactly the caller's sixteen bytes with the
version and variant fields set: every one of the other 122 bits is the
caller's. For every sixteen random bytes. -/
theorem uuid_v4_from_bytes_bytes (rand dst : Array UInt8) (fuel : Nat) (hr : rand.size = 16) (hd : dst.size = 16)
    (hf : 9 ≤ fuel) :
    uuid_v4_from_bytes rand dst fuel = some (.Ok 16, v4Bytes rand) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [← words_v4]
  unfold uuid_v4_from_bytes
  simp [hd, hr, get_be_0_8, get_be_8_8, version_bits_eq, variant_bits_eq, put_words_eq _ _ _ _ hd, UUID_SIZE]

/-- `uuid_v7_from_bytes` writes exactly the timestamp, big-endian, in bytes
0..5, version 7 over the high nibble of the first random byte, and the
variant over the top two bits of the third: 74 of the caller's 80 bits are
kept in place. For every timestamp below 2^48 and every ten random bytes. -/
theorem uuid_v7_from_bytes_bytes (unix_millis : UInt64) (rand dst : Array UInt8) (fuel : Nat)
    (hm : unix_millis ≤ 281474976710655) (hr : rand.size = 10) (hd : dst.size = 16) (hf : 9 ≤ fuel) :
    uuid_v7_from_bytes unix_millis rand dst fuel = some (.Ok 16, v7Bytes unix_millis rand) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hrange : ¬ (281474976710655 < unix_millis) := UInt64.not_lt.mpr hm
  rw [← words_v7]
  unfold uuid_v7_from_bytes
  simp [hd, hr, hrange, get_be_0_2, get_be_2_8, version_bits_eq, variant_bits_eq, put_words_eq _ _ _ _ hd, UUID_SIZE,
    UUID_V7_MILLIS_MAX]

/-- `uuid_v4` from the package's generator: the two words it draws, with
the two fields set. -/
theorem uuid_v4_eq (state st1 st2 : Array Xoshiro) (r1 r2 : UInt64) (dst : Array UInt8) (fuel : Nat) (hd : dst.size = 16)
    (h1 : random_next state fuel = some (r1, st1)) (h2 : random_next st1 fuel = some (r2, st2)) :
    uuid_v4 state dst fuel = some (.Ok 16, st2, words (versioned r1 4) (varianted r2)) := by
  unfold uuid_v4
  simp [hd, h1, h2, version_bits_eq, variant_bits_eq, put_words_eq _ _ _ _ hd, UUID_SIZE]

/-- `uuid_v7` from the package's generator: the timestamp, then the top 16
bits of the first draw, then its other 48 bits and the low 16 of the
second, with the two fields set. -/
theorem uuid_v7_eq (unix_millis : UInt64) (state st1 st2 : Array Xoshiro) (r1 r2 : UInt64) (dst : Array UInt8) (fuel : Nat)
    (hm : unix_millis ≤ 281474976710655) (hd : dst.size = 16)
    (h1 : random_next state fuel = some (r1, st1)) (h2 : random_next st1 fuel = some (r2, st2)) :
    uuid_v7 unix_millis state dst fuel =
      some (.Ok 16, st2, words (versioned ((unix_millis <<< 16) ||| (r1 >>> 48)) 7) (varianted ((r1 <<< 16) ||| (r2 &&& 65535)))) := by
  have hrange : ¬ (281474976710655 < unix_millis) := UInt64.not_lt.mpr hm
  unfold uuid_v7
  simp [hd, hrange, h1, h2, version_bits_eq, variant_bits_eq, put_words_eq _ _ _ _ hd, UUID_SIZE, UUID_V7_MILLIS_MAX]

/-- The timestamp bytes of a `uuid_v7` value are the clock reading,
big-endian, whatever was drawn. -/
theorem words_v7_millis (ms lo16 low : UInt64) (hl : lo16 < 65536) :
    ∀ i, i < 6 → (words (versioned ((ms <<< 16) ||| lo16) 7) (varianted low)).getD i 0 = (v7Bytes ms #[]).getD i 0 := by
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [words, v7Bytes, versioned]; try bv_decide (config := { timeout := 120 }))

/-! ## The end of the monotonic generator's range

`UuidLaws.lean` proves that `uuid_v7_monotonic` answers CounterOverflow
exactly when `exhausted` holds, and that every state a generator reaches is
well formed (`advance_wf`). On well-formed states the refusal is one state:
the last timestamp with the last counter value (RFC 9562 section 6.2).
https://datatracker.ietf.org/doc/html/rfc9562#section-6.2 -/

/-- On a state a generator can reach, and a clock reading that fits in 48
bits, the generator is exhausted exactly at timestamp `2^48 - 1` with
counter `2^42 - 1`: every other state has a successor at every clock
reading, forward, equal or backward. -/
theorem exhausted_wf_iff (g : UuidV7State) (now : UInt64) (hw : Wf g) (hm : now ≤ 281474976710655) :
    exhausted g now = true ↔ (g.millis = 281474976710655 ∧ g.counter = 4398046511103) := by
  obtain ⟨m, c⟩ := g
  simp only [exhausted, Wf] at *
  obtain ⟨hw1, hw2⟩ := hw
  constructor
  · intro h
    constructor <;> bv_decide (config := { timeout := 120 })
  · rintro ⟨h1, h2⟩
    bv_decide (config := { timeout := 120 })

/-- A record restored with a timestamp above `2^48 - 1` (which no generator
produces) is exhausted at every admissible clock reading. -/
theorem exhausted_of_bad_millis (g : UuidV7State) (now : UInt64) (hg : 281474976710655 < g.millis)
    (hm : now ≤ 281474976710655) : exhausted g now = true := by
  obtain ⟨m, c⟩ := g
  simp only [exhausted] at *
  bv_decide (config := { timeout := 120 })

end Oak.Stdlib.Uuid
