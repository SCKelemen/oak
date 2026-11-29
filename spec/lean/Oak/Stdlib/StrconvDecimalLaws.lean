import Oak.Stdlib.StrconvExtracted

/-!
# Oak.Stdlib.StrconvDecimalLaws — the decimal writer of the extracted `strconv`

The statements are over the definitions extracted from `stdlib/strconv.oak`
(`StrconvExtracted.lean`); nothing here is a hand-written model of the code.
The mathematical side is ordinary `Nat` arithmetic: digit `j` of a `c`-digit
number `v` is `v / 10 ^ (c - 1 - j) % 10`.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The ASCII byte of the digit of `v` with weight `10 ^ p`. -/
def digit_byte (v p : Nat) : UInt8 := UInt8.ofNat (48 + v / 10 ^ p % 10)

theorem digit_byte_toNat (v p : Nat) : (digit_byte v p).toNat = 48 + v / 10 ^ p % 10 := by
  have : v / 10 ^ p % 10 < 10 := Nat.mod_lt _ (by omega)
  simp only [digit_byte, UInt8.toNat_ofNat']
  omega

/-- `decimal_len_u64` is the exact digit count: the value is below `10 ^ c`
and, unless it is a single digit, at least `10 ^ (c - 1)`. -/
theorem decimal_len_u64_spec (value : UInt64) (fuel : Nat) :
    ∃ c : UInt32, decimal_len_u64 value fuel = some c ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 20 ∧
      value.toNat < 10 ^ c.toNat ∧ (c.toNat = 1 ∨ 10 ^ (c.toNat - 1) ≤ value.toNat) := by
  have hb := value.toNat_lt
  simp only [decimal_len_u64, pure, UInt64.lt_iff_toNat_lt]
  repeat' split
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp_all
  all_goals omega

/-- The pair table holds the tens digit of `r` at `2 * r`. -/
theorem digit_pairs_tens : ∀ r, r < 100 → DIGIT_PAIRS.getD (2 * r) 0 = UInt8.ofNat (48 + r / 10) := by
  decide

/-- The pair table holds the units digit of `r` at `2 * r + 1`. -/
theorem digit_pairs_units : ∀ r, r < 100 → DIGIT_PAIRS.getD (2 * r + 1) 0 = UInt8.ofNat (48 + r % 10) := by
  decide

/-- The writer's loop invariant. Relative to the original destination `orig`,
`dst` has the same size, holds the digits of `v` with weights below
`10 ^ (e - a)` in `[a, e)`, and is unchanged everywhere else. -/
def Written (orig dst : Array UInt8) (v e a : Nat) : Prop :=
  dst.size = orig.size ∧ a ≤ e ∧ e ≤ orig.size ∧
  (∀ j, a ≤ j → j < e → dst.getD j 0 = digit_byte v (e - 1 - j)) ∧
  (∀ j, j < a ∨ e ≤ j → dst[j]? = orig[j]?)

theorem written_start (orig : Array UInt8) (v e : Nat) (h : e ≤ orig.size) : Written orig orig v e e :=
  ⟨rfl, Nat.le_refl _, h, fun j h1 h2 => by omega, fun _ _ => rfl⟩

/-- Storing the next digit below the written run extends the run by one. -/
theorem written_one {orig dst : Array UInt8} {v e a : Nat} (h : Written orig dst v e a) (ha : 1 ≤ a) :
    Written orig (dst.setIfInBounds (a - 1) (digit_byte v (e - a))) v e (a - 1) := by
  obtain ⟨hs, hae, hes, hd, hf⟩ := h
  refine ⟨by simp [hs], by omega, hes, ?_, ?_⟩
  · intro j h1 h2
    by_cases hj : a - 1 = j
    · subst hj
      have hlt : a - 1 < dst.size := by omega
      have he : e - 1 - (a - 1) = e - a := by omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt hlt, he]
    · have := hd j (by omega) h2
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hj] using this
  · intro j hj
    have hne : a - 1 ≠ j := by omega
    rw [Array.getElem?_setIfInBounds_ne hne]
    exact hf j (by omega)

/-- Storing a pair in program order (tens below units) extends the run by two. -/
theorem written_pair {orig dst : Array UInt8} {v e a : Nat} (h : Written orig dst v e a) (ha : 2 ≤ a) :
    Written orig ((dst.setIfInBounds (a - 2) (digit_byte v (e - a + 1))).setIfInBounds (a - 1) (digit_byte v (e - a))) v e (a - 2) := by
  obtain ⟨hs, hae, hes, hd, hf⟩ := h
  refine ⟨by simp [hs], by omega, hes, ?_, ?_⟩
  · intro j h1 h2
    by_cases hj : a - 1 = j
    · subst hj
      have hlt : a - 1 < (dst.setIfInBounds (a - 2) (digit_byte v (e - a + 1))).size := by simp; omega
      have he : e - 1 - (a - 1) = e - a := by omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt hlt, he]
    · by_cases hk : a - 2 = j
      · subst hk
        have hlt : a - 2 < dst.size := by omega
        have he : e - 1 - (a - 2) = e - a + 1 := by omega
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hj,
          Array.getElem?_setIfInBounds_self_of_lt hlt, he]
      · have := hd j (by omega) h2
        simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hj,
          Array.getElem?_setIfInBounds_ne hk] using this
  · intro j hj
    have h1 : a - 1 ≠ j := by omega
    have h2 : a - 2 ≠ j := by omega
    rw [Array.getElem?_setIfInBounds_ne h1, Array.getElem?_setIfInBounds_ne h2]
    exact hf j (by omega)

/-- The two digits a pair step produces, in terms of the original value. -/
theorem pair_digits (v k : Nat) :
    v / 10 ^ k % 100 / 10 = v / 10 ^ (k + 1) % 10 ∧ v / 10 ^ k % 100 % 10 = v / 10 ^ k % 10 ∧
      v / 10 ^ k / 100 = v / 10 ^ (k + 2) := by
  have h1 : v / 10 ^ (k + 1) = v / 10 ^ k / 10 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have h2 : v / 10 ^ (k + 2) = v / 10 ^ k / 100 := by
    rw [show k + 2 = k + 1 + 1 from rfl, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.div_div_eq_div_mul]
  rw [h1, h2]
  omega

/-- A quotient that is still at least `10 ^ m` bounds the weight below the
digit count. -/
theorem weight_bound (v c k m : Nat) (hv : v < 10 ^ c) (hw : 10 ^ m ≤ v / 10 ^ k) : k + m < c := by
  have hpos : 0 < 10 ^ k := Nat.pow_pos (by omega)
  have h1 : 10 ^ m * 10 ^ k ≤ v := (Nat.le_div_iff_mul_le hpos).mp hw
  rw [← Nat.pow_add] at h1
  have h2 : 10 ^ (m + k) < 10 ^ c := Nat.lt_of_le_of_lt h1 hv
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp h2
  omega

/-- The 64-bit pair loop preserves the invariant, keeps the remaining value
equal to the unwritten high part, and ends below `2 ^ 32`. -/
theorem write_loop1 (orig : Array UInt8) (v e c : Nat) (hv : v < 10 ^ c) (hce : c ≤ e) (he : e < 4294967296) :
    ∀ (fuel : Nat) (dst : Array UInt8) (at_ : UInt32) (wide : UInt64),
      Written orig dst v e at_.toNat → wide.toNat = v / 10 ^ (e - at_.toNat) →
      e - at_.toNat < c → 0 < fuel → c ≤ e - at_.toNat + 2 * fuel →
      ∃ out at' wide', write_decimal.loop1 dst at_ wide fuel = some (out, at', wide') ∧
        Written orig out v e at'.toNat ∧ wide'.toNat = v / 10 ^ (e - at'.toNat) ∧
        e - at'.toNat < c ∧ wide'.toNat ≤ 4294967295 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro dst at_ wide hw hq hkc _ hf
    unfold write_decimal.loop1
    by_cases hbig : (4294967295 : UInt64) < wide
    · have hbn : 4294967295 < wide.toNat := by simpa [UInt64.lt_iff_toNat_lt] using hbig
      have hk := weight_bound v c (e - at_.toNat) 2 hv (by rw [← hq]; omega)
      have hae := hw.2.1
      have hat : (at_ - 2).toNat = at_.toNat - 2 := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have hat1 : (at_ - 2 + 1).toNat = at_.toNat - 1 := by
        rw [UInt32.toNat_add, hat]
        change (at_.toNat - 2 + 1) % 4294967296 = _
        omega
      have hr : wide.toNat % 100 < 100 := Nat.mod_lt _ (by omega)
      have hpair : ((wide % 100).toUInt32 * 2).toNat = 2 * (wide.toNat % 100) := by
        simp only [UInt32.toNat_mul, UInt64.toNat_toUInt32, UInt64.toNat_mod]
        change wide.toNat % 100 % 4294967296 * 2 % 4294967296 = _
        omega
      have hpair1 : ((wide % 100).toUInt32 * 2 + 1).toNat = 2 * (wide.toNat % 100) + 1 := by
        rw [UInt32.toNat_add, hpair]
        change (2 * (wide.toNat % 100) + 1) % 4294967296 = _
        omega
      obtain ⟨d1, d2, d3⟩ := pair_digits v (e - at_.toNat)
      have hstep := written_pair hw (by omega : 2 ≤ at_.toNat)
      have ht : DIGIT_PAIRS.getD ((wide % 100).toUInt32 * 2).toNat 0 = digit_byte v (e - at_.toNat + 1) := by
        rw [hpair, digit_pairs_tens _ hr, digit_byte, hq, d1]
      have hu : DIGIT_PAIRS.getD ((wide % 100).toUInt32 * 2 + 1).toNat 0 = digit_byte v (e - at_.toNat) := by
        rw [hpair1, digit_pairs_units _ hr, digit_byte, hq, d2]
      have hq' : (wide / 100).toNat = v / 10 ^ (e - (at_ - 2).toNat) := by
        rw [UInt64.toNat_div, hat, hq]
        change v / 10 ^ (e - at_.toNat) / 100 = _
        rw [d3]
        congr 2
        omega
      have hi := ih (((dst.setIfInBounds (at_.toNat - 2) (digit_byte v (e - at_.toNat + 1))).setIfInBounds
          (at_.toNat - 1) (digit_byte v (e - at_.toNat)))) (at_ - 2) (wide / 100)
        (by rw [hat]; exact hstep) hq' (by rw [hat]; omega) (by omega) (by rw [hat]; omega)
      simp only [hbig, decide_true, ite_true, hat, hat1, ht, hu]
      exact hi
    · have hsmall : wide.toNat ≤ 4294967295 := by
        have : ¬ (4294967295 < wide.toNat) := by simpa [UInt64.lt_iff_toNat_lt] using hbig
        omega
      simp only [hbig, decide_false, Bool.false_eq_true, ite_false, pure]
      exact ⟨dst, at_, wide, rfl, hw, hq, hkc, hsmall⟩

/-- The 32-bit pair loop preserves the same invariant and ends below 100. -/
theorem write_loop2 (orig : Array UInt8) (v e c : Nat) (hv : v < 10 ^ c) (hce : c ≤ e) (he : e < 4294967296) :
    ∀ (fuel : Nat) (dst : Array UInt8) (at_ : UInt32) (rest : UInt32),
      Written orig dst v e at_.toNat → rest.toNat = v / 10 ^ (e - at_.toNat) →
      e - at_.toNat < c → 0 < fuel → c ≤ e - at_.toNat + 2 * fuel →
      ∃ out at' rest', write_decimal.loop2 dst at_ rest fuel = some (out, at', rest') ∧
        Written orig out v e at'.toNat ∧ rest'.toNat = v / 10 ^ (e - at'.toNat) ∧
        e - at'.toNat < c ∧ rest'.toNat < 100 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro dst at_ rest hw hq hkc _ hf
    unfold write_decimal.loop2
    by_cases hbig : (100 : UInt32) ≤ rest
    · have hbn : 100 ≤ rest.toNat := by simpa [UInt32.le_iff_toNat_le] using hbig
      have hk := weight_bound v c (e - at_.toNat) 2 hv (by rw [← hq]; omega)
      have hae := hw.2.1
      have hrl := rest.toNat_lt
      have hat : (at_ - 2).toNat = at_.toNat - 2 := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have hat1 : (at_ - 2 + 1).toNat = at_.toNat - 1 := by
        rw [UInt32.toNat_add, hat]
        change (at_.toNat - 2 + 1) % 4294967296 = _
        omega
      have hr : rest.toNat % 100 < 100 := Nat.mod_lt _ (by omega)
      have hpair : (rest % 100 * 2).toNat = 2 * (rest.toNat % 100) := by
        simp only [UInt32.toNat_mul, UInt32.toNat_mod]
        change rest.toNat % 100 * 2 % 4294967296 = _
        omega
      have hpair1 : (rest % 100 * 2 + 1).toNat = 2 * (rest.toNat % 100) + 1 := by
        rw [UInt32.toNat_add, hpair]
        change (2 * (rest.toNat % 100) + 1) % 4294967296 = _
        omega
      obtain ⟨d1, d2, d3⟩ := pair_digits v (e - at_.toNat)
      have hstep := written_pair hw (by omega : 2 ≤ at_.toNat)
      have ht : DIGIT_PAIRS.getD (rest % 100 * 2).toNat 0 = digit_byte v (e - at_.toNat + 1) := by
        rw [hpair, digit_pairs_tens _ hr, digit_byte, hq, d1]
      have hu : DIGIT_PAIRS.getD (rest % 100 * 2 + 1).toNat 0 = digit_byte v (e - at_.toNat) := by
        rw [hpair1, digit_pairs_units _ hr, digit_byte, hq, d2]
      have hq' : (rest / 100).toNat = v / 10 ^ (e - (at_ - 2).toNat) := by
        rw [UInt32.toNat_div, hat, hq]
        change v / 10 ^ (e - at_.toNat) / 100 = _
        rw [d3]
        congr 2
        omega
      have hi := ih (((dst.setIfInBounds (at_.toNat - 2) (digit_byte v (e - at_.toNat + 1))).setIfInBounds
          (at_.toNat - 1) (digit_byte v (e - at_.toNat)))) (at_ - 2) (rest / 100)
        (by rw [hat]; exact hstep) hq' (by rw [hat]; omega) (by omega) (by rw [hat]; omega)
      simp only [ge_iff_le, hbig, decide_true, ite_true, hat, hat1, ht, hu]
      exact hi
    · have hsmall : rest.toNat < 100 := by
        have : ¬ (100 ≤ rest.toNat) := by simpa [UInt32.le_iff_toNat_le] using hbig
        omega
      simp only [ge_iff_le, hbig, decide_false, Bool.false_eq_true, ite_false, pure]
      exact ⟨dst, at_, rest, rfl, hw, hq, hkc, hsmall⟩

/-- A quotient below `10 ^ m` bounds the digit count from above. -/
theorem count_bound (v c k m : Nat) (hc : c = 1 ∨ 10 ^ (c - 1) ≤ v) (hw : v / 10 ^ k < 10 ^ m) (hm : 0 < m) :
    c ≤ k + m := by
  rcases hc with hc | hc
  · omega
  · have hpos : 0 < 10 ^ k := Nat.pow_pos (by omega)
    have h1 : v < 10 ^ m * 10 ^ k := (Nat.div_lt_iff_lt_mul hpos).mp hw
    rw [← Nat.pow_add] at h1
    have h2 : 10 ^ (c - 1) < 10 ^ (m + k) := Nat.lt_of_le_of_lt hc h1
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp h2
    omega

/-- `write_decimal` places exactly the `c` digits of the value in
`[end - c, end)` and changes nothing else. -/
theorem write_decimal_exact (orig : Array UInt8) (end_ : UInt32) (value : UInt64) (c fuel : Nat)
    (hv : value.toNat < 10 ^ c) (hc : c = 1 ∨ 10 ^ (c - 1) ≤ value.toNat) (hc1 : 1 ≤ c) (hc20 : c ≤ 20)
    (hce : c ≤ end_.toNat) (hes : end_.toNat ≤ orig.size) (hfuel : 11 ≤ fuel) :
    ∃ out, write_decimal orig end_ value fuel = some ((), out) ∧
      Written orig out value.toNat end_.toNat (end_.toNat - c) := by
  have he := end_.toNat_lt
  obtain ⟨d1, a1, w1, h1, hw1, hq1, hk1, hs1⟩ := write_loop1 orig value.toNat end_.toNat c hv hce he fuel orig end_ value
    (written_start orig _ _ hes) (by simp) (by omega) (by omega) (by omega)
  have hr1 : w1.toUInt32.toNat = value.toNat / 10 ^ (end_.toNat - a1.toNat) := by
    rw [UInt64.toNat_toUInt32, ← hq1]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨d2, a2, r2, h2, hw2, hq2, hk2, hs2⟩ := write_loop2 orig value.toNat end_.toNat c hv hce he fuel d1 a1 w1.toUInt32
    hw1 hr1 hk1 (by omega) (by omega)
  have ha2 := hw2.2.1
  have hl2 := a2.toNat_lt
  obtain ⟨p1, p2, p3⟩ := pair_digits value.toNat (end_.toNat - a2.toNat)
  unfold write_decimal
  simp only [bind, pure, Option.bind, h1, h2]
  by_cases hten : (10 : UInt32) ≤ r2
  · have htn : 10 ≤ r2.toNat := by simpa [UInt32.le_iff_toNat_le] using hten
    have hk := weight_bound value.toNat c (end_.toNat - a2.toNat) 1 hv (by rw [← hq2]; omega)
    have hcb := count_bound value.toNat c (end_.toNat - a2.toNat) 2 hc (by rw [← hq2]; omega) (by omega)
    have hm2 : (a2 - 2).toNat = a2.toNat - 2 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; rfl
    have hm1 : (a2 - 1).toNat = a2.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; rfl
    have hmod : r2.toNat % 100 = r2.toNat := Nat.mod_eq_of_lt hs2
    have hpair : (r2 * 2).toNat = 2 * r2.toNat := by
      rw [UInt32.toNat_mul]
      change r2.toNat * 2 % 4294967296 = _
      omega
    have hpair1 : (r2 * 2 + 1).toNat = 2 * r2.toNat + 1 := by
      rw [UInt32.toNat_add, hpair]
      change (2 * r2.toNat + 1) % 4294967296 = _
      omega
    have ht : DIGIT_PAIRS.getD (r2 * 2).toNat 0 = digit_byte value.toNat (end_.toNat - a2.toNat + 1) := by
      rw [hpair, digit_pairs_tens _ hs2, digit_byte, ← p1, ← hq2, hmod]
    have hu : DIGIT_PAIRS.getD (r2 * 2 + 1).toNat 0 = digit_byte value.toNat (end_.toNat - a2.toNat) := by
      rw [hpair1, digit_pairs_units _ hs2, digit_byte, ← p2, ← hq2, hmod]
    have hstep := written_pair hw2 (by omega : 2 ≤ a2.toNat)
    simp only [ge_iff_le, hten, decide_true, ite_true, hm2, hm1, ht, hu]
    refine ⟨_, rfl, ?_⟩
    have : end_.toNat - c = a2.toNat - 2 := by omega
    rw [this]
    exact hstep
  · have htn : r2.toNat < 10 := by
      have : ¬ (10 ≤ r2.toNat) := by simpa [UInt32.le_iff_toNat_le] using hten
      omega
    have hcb := count_bound value.toNat c (end_.toNat - a2.toNat) 1 hc (by rw [← hq2]; omega) (by omega)
    have hm1 : (a2 - 1).toNat = a2.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; rfl
    have hb : (48 : UInt8) + r2.toUInt8 = digit_byte value.toNat (end_.toNat - a2.toNat) := by
      apply UInt8.toNat_inj.mp
      rw [digit_byte_toNat, ← hq2, UInt8.toNat_add, UInt32.toNat_toUInt8]
      change (48 + r2.toNat % 256) % 256 = _
      omega
    have hstep := written_one hw2 (by omega : 1 ≤ a2.toNat)
    simp only [ge_iff_le, hten, decide_false, Bool.false_eq_true, ite_false, hm1, hb]
    refine ⟨_, rfl, ?_⟩
    have : end_.toNat - c = a2.toNat - 1 := by omega
    rw [this]
    exact hstep

theorem size_toUInt32_toNat (a : Array UInt8) (h : a.size < 4294967296) : a.size.toUInt32.toNat = a.size := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' h]

/-- The complete behavior of `format_u64`. With `c` the exact digit count:
when `c` bytes fit at `offset` the result is `Ok c` and the destination
holds exactly the digits there and its former contents elsewhere; when they
do not fit the result is `BufferTooSmall` and the destination is the input
destination. Both cases terminate with any fuel of at least 11. -/
theorem format_u64_exact (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel : Nat)
    (hfuel : 11 ≤ fuel) (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, decimal_len_u64 value fuel = some c ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 20 ∧
      value.toNat < 10 ^ c.toNat ∧ (c.toNat = 1 ∨ 10 ^ (c.toNat - 1) ≤ value.toNat) ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_u64 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          Written dst out value.toNat (offset.toNat + c.toNat) offset.toNat) ∧
      (dst.size < offset.toNat + c.toNat →
        format_u64 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨c, hc, h1, h20, hv, hlow⟩ := decimal_len_u64_spec value fuel
  have hn := size_toUInt32_toNat dst hsize
  refine ⟨c, hc, h1, h20, hv, hlow, ?_, ?_⟩
  · intro hfit
    have ho : offset ≤ dst.size.toUInt32 := UInt32.le_iff_toNat_le.mpr (by rw [hn]; omega)
    have hcnt : c ≤ dst.size.toUInt32 - offset := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ ho, hn]; omega
    have hend : (offset + c).toNat = offset.toNat + c.toNat := by
      rw [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨out, hw, hwr⟩ := write_decimal_exact dst (offset + c) value c.toNat fuel hv hlow h1 h20
      (by rw [hend]; omega) (by rw [hend]; exact hfit) hfuel
    refine ⟨out, ?_, ?_⟩
    · unfold format_u64
      simp only [bind, pure, Option.bind, hc, ho, hcnt, decide_true, Bool.and_self, ite_true, hw]
    · have : (offset + c).toNat - c.toNat = offset.toNat := by rw [hend]; omega
      rw [hend] at hwr
      rw [hend] at this
      rw [this] at hwr
      exact hwr
  · intro hsmall
    unfold format_u64
    by_cases ho : offset ≤ dst.size.toUInt32
    · have hcnt : ¬ (c ≤ dst.size.toUInt32 - offset) := by
        rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ ho, hn]
        have := UInt32.le_iff_toNat_le.mp ho
        rw [hn] at this
        omega
      simp only [bind, pure, Option.bind, hc, ho, hcnt, decide_true, decide_false, Bool.and_false,
        Bool.false_eq_true, ite_false]
    · simp only [bind, pure, Option.bind, hc, ho, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- A digit byte is an ASCII decimal digit. -/
theorem digit_byte_is_digit (v p : Nat) : 48 ≤ (digit_byte v p).toNat ∧ (digit_byte v p).toNat ≤ 57 := by
  have : v / 10 ^ p % 10 < 10 := Nat.mod_lt _ (by omega)
  rw [digit_byte_toNat]
  omega

/-- What a successful `format_u64` leaves behind, read off the invariant:
the size is unchanged, byte `offset + j` is digit `j` from the most
significant, each written byte is an ASCII digit, and every byte outside
`[offset, offset + c)` is the input's. -/
theorem format_u64_written {dst out : Array UInt8} {v o c : Nat} (h : Written dst out v (o + c) o) :
    out.size = dst.size ∧
      (∀ j, j < c → out.getD (o + j) 0 = digit_byte v (c - 1 - j)) ∧
      (∀ j, j < c → 48 ≤ (out.getD (o + j) 0).toNat ∧ (out.getD (o + j) 0).toNat ≤ 57) ∧
      (∀ k, k < o ∨ o + c ≤ k → out[k]? = dst[k]?) := by
  obtain ⟨hs, _, _, hd, hf⟩ := h
  have hb : ∀ j, j < c → out.getD (o + j) 0 = digit_byte v (c - 1 - j) := by
    intro j hj
    have := hd (o + j) (by omega) (by omega)
    rw [this]
    congr 1
    omega
  exact ⟨hs, hb, fun j hj => by rw [hb j hj]; exact digit_byte_is_digit _ _, hf⟩

/-- The narrower unsigned formatters are `format_u64` of the widened value. -/
theorem format_u32_eq (dst : Array UInt8) (offset : UInt32) (value : UInt32) (fuel : Nat) :
    format_u32 dst offset value fuel = format_u64 dst offset value.toUInt64 fuel := by
  unfold format_u32
  cases format_u64 dst offset value.toUInt64 fuel <;> rfl

theorem format_u16_eq (dst : Array UInt8) (offset : UInt32) (value : UInt16) (fuel : Nat) :
    format_u16 dst offset value fuel = format_u64 dst offset value.toUInt64 fuel := by
  unfold format_u16
  cases format_u64 dst offset value.toUInt64 fuel <;> rfl

theorem format_u8_eq (dst : Array UInt8) (offset : UInt32) (value : UInt8) (fuel : Nat) :
    format_u8 dst offset value fuel = format_u64 dst offset value.toUInt64 fuel := by
  unfold format_u8
  cases format_u64 dst offset value.toUInt64 fuel <;> rfl

/-- The published maximum sizes are exact upper bounds on the digit count. -/
theorem decimal_len_u64_max (value : UInt64) (fuel : Nat) (c : UInt32)
    (h : decimal_len_u64 value fuel = some c) : c.toNat ≤ 20 := by
  obtain ⟨c', hc, _, h20, _, _⟩ := decimal_len_u64_spec value fuel
  rw [h] at hc
  cases hc
  exact h20

theorem decimal_len_u32_max (value : UInt32) (fuel : Nat) (c : UInt32)
    (h : decimal_len_u64 value.toUInt64 fuel = some c) : c.toNat ≤ 10 := by
  obtain ⟨c', hc, _, _, _, hlow⟩ := decimal_len_u64_spec value.toUInt64 fuel
  rw [h] at hc
  cases hc
  have hb := value.toNat_lt
  exact count_bound value.toUInt64.toNat c.toNat 0 10 hlow (by simp; omega) (by omega)

theorem decimal_len_u16_max (value : UInt16) (fuel : Nat) (c : UInt32)
    (h : decimal_len_u64 value.toUInt64 fuel = some c) : c.toNat ≤ 5 := by
  obtain ⟨c', hc, _, _, _, hlow⟩ := decimal_len_u64_spec value.toUInt64 fuel
  rw [h] at hc
  cases hc
  have hb := value.toNat_lt
  exact count_bound value.toUInt64.toNat c.toNat 0 5 hlow (by simp; omega) (by omega)

theorem decimal_len_u8_max (value : UInt8) (fuel : Nat) (c : UInt32)
    (h : decimal_len_u64 value.toUInt64 fuel = some c) : c.toNat ≤ 3 := by
  obtain ⟨c', hc, _, _, _, hlow⟩ := decimal_len_u64_spec value.toUInt64 fuel
  rw [h] at hc
  cases hc
  have hb := value.toNat_lt
  exact count_bound value.toUInt64.toNat c.toNat 0 3 hlow (by simp; omega) (by omega)

end Oak.Stdlib.Strconv
