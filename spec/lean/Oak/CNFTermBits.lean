import Oak.CNFEmissionExtracted

namespace Oak.CNFTermBits

open Oak.CNFEmission

/-- Advancing the checked record cursor agrees with indexing the next
eight-word term, including the UInt32 arithmetic of the original decoder. -/
theorem cursor_next (base t : UInt32) : base + t * 8 + 8 = base + (t + 1) * 8 := by
  simp [UInt32.add_mul, UInt32.add_assoc]

/-- The low bit followed by the bits of the logical right shift. -/
def digit (v : UInt64) : Nat → UInt32
  | 0 => (v &&& 1).toUInt32
  | k + 1 => digit (v >>> 1) k

private theorem digit_testBit (v : UInt64) (k : Nat) :
    digit v k = (if v.toNat.testBit k then 1 else 0) := by
  induction k generalizing v with
  | zero =>
    rw [digit, Nat.testBit_zero]
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and]
    change (v.toNat &&& 1) % 4294967296 = _
    rw [Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases h : v.toNat % 2 = 1
    · simp [h]
    · simp [h]; omega
  | succ k ih =>
    rw [digit, ih, UInt64.toNat_shiftRight]
    simp [Nat.testBit_shiftRight, Nat.add_comm]

/-- The publisher and the original two-word representation select the same
bit on either side of lane 32. -/
theorem packed_digit (lo hi : UInt32) (i : Nat) (bounded : i < 64) :
    digit ((hi.toUInt64 <<< 32) ||| lo.toUInt64) i =
      (if (if i < 32 then lo.toNat.testBit i else hi.toNat.testBit (i - 32)) then BDD_TRUE else BDD_FALSE) := by
  rw [digit_testBit, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases low : i < 32
  · simp [low, bounded, show ¬32 ≤ i by omega, BDD_TRUE, BDD_FALSE]
  · have loBound : lo.toNat < 2 ^ 32 := lo.toNat_lt
    have upper := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le loBound
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 32 ≤ i by omega)))
    simp [low, upper, bounded, show 32 ≤ i by omega, BDD_TRUE, BDD_FALSE]

/-- All positions from the cursor onward receive their generated lane.
Earlier positions and the array length retain their original values. -/
private def Written (initial out : Array UInt32) (i : Nat) (value : UInt64) : Prop :=
  out.size = initial.size ∧ ∀ k, out.getD k 0 = if i ≤ k ∧ k < initial.size then
    digit value (k - i) else initial.getD k 0

private theorem step_nat (i : UInt32) (h : i.toNat < 64) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  · change i.toNat + 1 < 4294967296; omega

private theorem end_written (a : Array UInt32) (value : UInt64) : Written a a a.size value := by
  refine ⟨rfl, fun k => ?_⟩
  simp [show ¬(a.size ≤ k ∧ k < a.size) by omega]

private theorem step_written {a r : Array UInt32} {i : Nat} {v : UInt64} (hi : i < a.size)
    (rest : Written (a.setIfInBounds i (digit v 0)) r (i + 1) (v >>> 1)) :
    Written a r i v := by
  refine ⟨by simpa using rest.1, fun k => ?_⟩
  rw [rest.2 k]
  simp only [Array.size_setIfInBounds]
  by_cases same : i = k
  · subst k
    simp [hi, show ¬ i + 1 ≤ i by omega, Array.getD_eq_getD_getElem?, digit]
  · by_cases live : i < k ∧ k < a.size
    · have off : k - i = (k - (i + 1)) + 1 := by omega
      simp [show i + 1 ≤ k by omega, show i ≤ k by omega, live.2, off, digit]
    · have a1 : ¬(i + 1 ≤ k ∧ k < a.size) := by omega
      have a2 : ¬(i ≤ k ∧ k < a.size) := by omega
      simp [a1, a2, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne same]

private theorem loop_zero (fuel : Nat) (mem a : Array UInt32) (start : Nat) (i : UInt32)
    (hi : i.toNat ≤ a.size) (small : a.size ≤ 64) (enough : a.size - i.toNat < fuel) :
    ∃ r j, cnf_store_literal.loop2 mem a start i fuel = some (mem, r, j) ∧ Written a r i.toNat 0 := by
  induction fuel generalizing a i with
  | zero => omega
  | succ fuel ih =>
    have sz : a.size.toUInt32.toNat = a.size := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]; omega
    by_cases more : i.toNat < a.size
    · have lt : i < a.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by simpa [sz] using more)
      have next := step_nat i (by omega)
      let a' := a.setIfInBounds i.toNat BDD_FALSE
      have size : a'.size = a.size := by simp [a']
      obtain ⟨r, j, run, wrote⟩ := ih a' (i + 1) (by omega) (by omega) (by omega)
      refine ⟨r, j, ?_, ?_⟩
      · simpa [cnf_store_literal.loop2, lt, a'] using run
      · rw [next] at wrote
        exact step_written more wrote
    · have stop : ¬i < a.size.toUInt32 := by rw [UInt32.lt_iff_toNat_lt, sz]; omega
      refine ⟨a, i, by simp [cnf_store_literal.loop2, stop], ?_⟩
      rw [show i.toNat = a.size by omega]
      exact end_written _ _

private theorem both_loops (f z : Nat) (mem a : Array UInt32) (start : Nat)
    (i : UInt32) (v : UInt64) (hi : i.toNat ≤ a.size) (small : a.size ≤ 64)
    (enough : a.size - i.toNat < f) (enoughZ : a.size - i.toNat < z) :
    ∃ mid j rem, cnf_store_literal.loop1 mem a start i v f = some (mem, mid, j, rem) ∧
      mid.size = a.size ∧ ∀ outer, ∃ r k, cnf_store_literal.loop2 outer mid start j z = some (outer, r, k) ∧
        Written a r i.toNat v := by
  induction f generalizing a i v with
  | zero => omega
  | succ f ih =>
    have sz : a.size.toUInt32.toNat = a.size := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]; omega
    by_cases more : i < a.size.toUInt32 ∧ v ≠ 0
    · have ilt : i.toNat < a.size := by simpa [sz] using UInt32.lt_iff_toNat_lt.mp more.1
      have next := step_nat i (by omega)
      let a' := a.setIfInBounds i.toNat (digit v 0)
      have size : a'.size = a.size := by simp [a']
      obtain ⟨mid, j, rem, run, midSize, after⟩ := ih a' (i + 1) (v >>> 1) (by omega) (by omega) (by omega) (by omega)
      refine ⟨mid, j, rem, ?_, by omega, ?_⟩
      · simpa [cnf_store_literal.loop1, more.1, more.2, a', digit] using run
      · intro outer
        obtain ⟨r, k, runZ, wrote⟩ := after outer
        refine ⟨r, k, runZ, ?_⟩
        rw [next] at wrote
        exact step_written ilt wrote
    · refine ⟨a, i, v, ?_, rfl, ?_⟩
      · simp [cnf_store_literal.loop1, more]
      · intro outer
        obtain ⟨r, k, run, wrote⟩ := loop_zero z outer a start i hi small enoughZ
        refine ⟨r, k, run, wrote.1, ?_⟩
        intro n
        rw [wrote.2 n]
        by_cases zero : v = 0
        · rw [zero]
        · have stop : ¬i < a.size.toUInt32 := fun lt => more ⟨lt, zero⟩
          have endPos : i.toNat = a.size := by rw [UInt32.lt_iff_toNat_lt, sz] at stop; omega
          simp [endPos, show ¬(a.size ≤ n ∧ n < a.size) by omega]

/-- The actual two-loop publisher fills exactly the selected term prefix with
the literal's lanes. All words preceding and following it are preserved. -/
theorem store_literal_frame (l : Layout) (mem : Array UInt32) (t w lo hi : UInt32) (fuel : Nat)
    (width : w.toNat ≤ 64) (enough : w.toNat < fuel)
    (fits : (l.bits_at + t * 64).toNat + w.toNat ≤ mem.size) :
    let start := (l.bits_at + t * 64).toNat
    ∃ r, cnf_store_literal l mem t w lo hi fuel =
        some ((), mem.extract 0 start ++ r ++ mem.extract (start + w.toNat) mem.size) ∧
      r.size = w.toNat ∧ ∀ j, j < w.toNat →
        r.getD j 0 = digit ((hi.toUInt64 <<< 32) ||| lo.toUInt64) j := by
  let start := (l.bits_at + t * 64).toNat
  let original := mem.extract start (start + w.toNat)
  let value := (hi.toUInt64 <<< 32) ||| lo.toUInt64
  change ∃ r, cnf_store_literal l mem t w lo hi fuel =
    some ((), mem.extract 0 start ++ r ++ mem.extract (start + w.toNat) mem.size) ∧
    r.size = w.toNat ∧ ∀ j, j < w.toNat → r.getD j 0 = digit value j
  have bound : start + w.toNat ≤ mem.size := fits
  have size : original.size = w.toNat := by simp only [original, Array.size_extract, Nat.min_eq_left bound, Nat.add_sub_cancel_left]
  obtain ⟨mid, j, rem, first, midSize, after⟩ := both_loops fuel fuel mem original start 0 value (by simp) (by omega)
    (by simpa [size] using enough) (by simpa [size] using enough)
  let pre := mem.extract 0 start
  let post := mem.extract (start + w.toNat) mem.size
  let m := pre ++ mid ++ post
  obtain ⟨r, k, finish, wrote⟩ := after m
  have preSize : pre.size = start := by simp [pre, Array.size_extract, Nat.min_eq_left (show start ≤ mem.size by omega)]
  have midN : mid.size = w.toNat := midSize.trans size
  have rN := wrote.1.trans size
  have keepPrefix : m.extract 0 start = pre := by
    change ((pre ++ mid) ++ post).extract 0 start = _
    rw [Array.append_assoc, ←preSize, Array.extract_append_left, Array.extract_size]
  have keepSuffix : m.extract (start + r.size) m.size = post := by
    change ((pre ++ mid) ++ post).extract (start + r.size) ((pre ++ mid) ++ post).size = _
    rw [show start + r.size = (pre ++ mid).size by simp [preSize, midN, rN]]
    rw [show ((pre ++ mid) ++ post).size = (pre ++ mid).size + post.size by rw [Array.size_append]]
    rw [Array.extract_append_right, Array.extract_size]
  refine ⟨r, ?_, rN, ?_⟩
  · unfold cnf_store_literal
    dsimp only []
    have first' : cnf_store_literal.loop1 mem
        (mem.extract (l.bits_at + t * 64).toNat ((l.bits_at + t * 64).toNat + w.toNat))
        (l.bits_at + t * 64).toNat 0 ((hi.toUInt64 <<< 32) ||| lo.toUInt64) fuel =
        some (mem, mid, j, rem) := first
    rw [first']
    change (do let (mem, r, _) ← cnf_store_literal.loop2 (pre ++ mid ++ mem.extract (start + mid.size) mem.size) mid start j fuel
               pure ((), mem.extract 0 start ++ r ++ mem.extract (start + r.size) mem.size)) = _
    rw [midN]
    change (do let (mem, r, _) ← cnf_store_literal.loop2 m mid start j fuel
               pure ((), mem.extract 0 start ++ r ++ mem.extract (start + r.size) mem.size)) = _
    rw [finish]
    change some ((), m.extract 0 start ++ r ++ m.extract (start + r.size) m.size) = _
    rw [keepPrefix, keepSuffix]
  · intro k hk
    rw [wrote.2 k]
    simp [size, hk]

end Oak.CNFTermBits
