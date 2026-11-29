import Oak.Stdlib.TestingPropertyExtracted

/-!
# Oak.Stdlib.TestingPropertyLaws — laws of the extracted `testing/property` draws

`stdlib/testing/property.oak` builds every generator on three tape reads
(`test_byte`, `word`, `wide`) and one scaling step (`scale`). These
theorems are about the extracted definitions themselves:

* `scale` is the fixed-point product `w * n / 2^32`: below `n`
  (`scale_lt`) and monotone in the word (`scale_mono`);
* `test_byte` and `word` are total on every tape, keep the one-cell cursor,
  consume at most one and four bytes, and read zero from an exhausted tape
  (`test_byte_total`, `word_total`, `word_exhausted`);
* `range` is total on every tape and inside `[low, high]` for every tape
  (`range_total`), draws `low` from an exhausted tape (`range_exhausted`),
  and is monotone in the word it reads (`range_mono`): a smaller word is a
  smaller value, which is the rule that makes tape shrinking shrink values;
* `chance` with numerator zero is false and with numerator equal to the
  denominator is true, on every tape (`chance_never`, `chance_always`);
* `budget` never exceeds its maximum (`budget_le`).

The tape length is assumed below `2^32`, the bound of an Oak view's length.
-/

namespace Oak.Stdlib.TestingProperty

theorem two_pow_32_eq : (2 : Nat) ^ 32 = 4294967296 := by decide

theorem two_pow_64_eq : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

/-! ## scale -/

/-- `scale` is total and computes the high half of the 64-bit product. -/
theorem scale_eq (w : UInt32) (n : UInt64) (fuel : Nat) (hn : n.toNat ≤ 2 ^ 32) :
    ∃ r, scale w n fuel = some r ∧ r.toNat = w.toNat * n.toNat / 2 ^ 32 := by
  refine ⟨_, rfl, ?_⟩
  have hw := UInt32.toNat_lt w
  have hprod : w.toNat * n.toNat < 2 ^ 64 := by
    have h1 : w.toNat * n.toNat ≤ w.toNat * 2 ^ 32 := Nat.mul_le_mul_left _ hn
    have h2 : w.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hw (by decide)
    have h3 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    omega
  have hdiv : w.toNat * n.toNat / 2 ^ 32 < 2 ^ 32 := by
    apply Nat.div_lt_of_lt_mul
    have h3 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    omega
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt32.toNat_toUInt64,
    Nat.mod_eq_of_lt hprod, show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hdiv]

/-- A scaled word is strictly below a non-zero bound. -/
theorem scale_lt (w : UInt32) (n : UInt64) (fuel : Nat) (hpos : 0 < n.toNat)
    (hn : n.toNat ≤ 2 ^ 32) :
    ∃ r, scale w n fuel = some r ∧ r.toNat < n.toNat := by
  obtain ⟨r, hr, hval⟩ := scale_eq w n fuel hn
  refine ⟨r, hr, ?_⟩
  rw [hval]
  apply Nat.div_lt_of_lt_mul
  exact Nat.mul_lt_mul_of_pos_right (UInt32.toNat_lt w) hpos

/-- `scale` is monotone in the word. -/
theorem scale_mono (w₁ w₂ : UInt32) (n : UInt64) (fuel₁ fuel₂ : Nat) (hn : n.toNat ≤ 2 ^ 32)
    (hle : w₁ ≤ w₂) :
    ∃ r₁ r₂, scale w₁ n fuel₁ = some r₁ ∧ scale w₂ n fuel₂ = some r₂ ∧ r₁.toNat ≤ r₂.toNat := by
  obtain ⟨r₁, h₁, v₁⟩ := scale_eq w₁ n fuel₁ hn
  obtain ⟨r₂, h₂, v₂⟩ := scale_eq w₂ n fuel₂ hn
  refine ⟨r₁, r₂, h₁, h₂, ?_⟩
  rw [v₁, v₂]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (UInt32.le_iff_toNat_le.mp hle))

/-! ## The tape cursor, `test_byte`, `word` -/

/-- The read position of a one-cell cursor array. -/
def cursor (choices : Array TestChoices) : Nat := (choices.getD 0 default).offset.toNat

/-- The big-endian 32-bit word at byte `off` of the tape. -/
def wordAt (data : Array UInt8) (off : Nat) : UInt32 :=
  ((data.getD off 0).toUInt32 <<< 24) ||| ((data.getD (off + 1) 0).toUInt32 <<< 16) |||
    ((data.getD (off + 2) 0).toUInt32 <<< 8) ||| (data.getD (off + 3) 0).toUInt32

theorem size_toUInt32 (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, Nat.mod_eq_of_lt h]

theorem size_one (choices : Array TestChoices) (hs : choices.size = 1) :
    (choices.size.toUInt32 == (1 : UInt32)) = true := by rw [hs]; decide

theorem cursor_set (choices : Array TestChoices) (hs : choices.size = 1) (t : TestChoices) :
    cursor (choices.setIfInBounds 0 t) = t.offset.toNat := by
  simp [cursor, hs]

/-- `test_byte` is total on every tape: it reads the byte at the cursor and
advances by one, or reads zero from an exhausted tape and leaves the cursor
where it was. -/
theorem test_byte_total (choices : Array TestChoices) (data : Array UInt8) (fuel : Nat)
    (hs : choices.size = 1) (hd : data.size < 2 ^ 32) :
    ∃ b choices', test_byte choices data fuel = some (b, choices') ∧ choices'.size = 1 ∧
      ((cursor choices < data.size ∧ b = data.getD (cursor choices) 0 ∧
          cursor choices' = cursor choices + 1) ∨
        (data.size ≤ cursor choices ∧ b = 0 ∧ choices' = choices)) := by
  unfold test_byte
  simp only [size_one choices hs, ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
  have hsz := size_toUInt32 data.size hd
  by_cases hlt : (choices.getD 0 default).offset < data.size.toUInt32
  · have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
    rw [hsz] at hlt'
    simp only [hlt, decide_true, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [hs], Or.inl ⟨hlt', rfl, ?_⟩⟩
    rw [cursor_set choices hs]
    simp only [UInt32.toNat_add]
    show _ = (choices.getD 0 default).offset.toNat + 1
    have : (1 : UInt32).toNat = 1 := by decide
    rw [this, two_pow_32_eq] at *; omega
  · have hlt' : data.size ≤ cursor choices := by
      have := mt UInt32.lt_iff_toNat_lt.mpr hlt
      rw [hsz] at this; unfold cursor; omega
    simp only [hlt, decide_false]
    exact ⟨_, _, rfl, hs, Or.inr ⟨hlt', rfl, rfl⟩⟩

/-- `word` is total on every tape: with four bytes left it reads them
big-endian and advances by four; otherwise it reads zero and moves the cursor
to the end of the tape. A draw never consumes more than four bytes. -/
theorem word_total (choices : Array TestChoices) (data : Array UInt8) (fuel : Nat)
    (hs : choices.size = 1) (hd : data.size < 2 ^ 32) :
    ∃ w choices', word choices data fuel = some (w, choices') ∧ choices'.size = 1 ∧
      ((cursor choices + 4 ≤ data.size ∧ w = wordAt data (cursor choices) ∧
          cursor choices' = cursor choices + 4) ∨
        (data.size < cursor choices + 4 ∧ w = 0 ∧ cursor choices' = data.size)) := by
  unfold word
  simp only [size_one choices hs, ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
  have hsz := size_toUInt32 data.size hd
  have hoff := UInt32.toNat_lt (choices.getD 0 default).offset
  have h4 : (4 : UInt32).toNat = 4 := by decide
  by_cases hfit : cursor choices + 4 ≤ data.size
  · have hfit' : (choices.getD 0 default).offset.toNat + 4 ≤ data.size := hfit
    have hc : (decide ((choices.getD 0 default).offset ≤ data.size.toUInt32) &&
        decide (data.size.toUInt32 - (choices.getD 0 default).offset ≥ 4)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ge_iff_le,
        UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt32.toNat_sub, hsz, h4]
      rw [two_pow_32_eq] at *; omega
    simp only [hc, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [hs], Or.inl ⟨hfit, ?_, ?_⟩⟩
    · have a1 : ((choices.getD 0 default).offset + 1).toNat = cursor choices + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        show _ = (choices.getD 0 default).offset.toNat + 1
        rw [two_pow_32_eq] at *; omega
      have a2 : ((choices.getD 0 default).offset + 2).toNat = cursor choices + 2 := by
        rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by decide]
        show _ = (choices.getD 0 default).offset.toNat + 2
        rw [two_pow_32_eq] at *; omega
      have a3 : ((choices.getD 0 default).offset + 3).toNat = cursor choices + 3 := by
        rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 by decide]
        show _ = (choices.getD 0 default).offset.toNat + 3
        rw [two_pow_32_eq] at *; omega
      rw [a1, a2, a3]; rfl
    · rw [cursor_set choices hs]
      simp only [UInt32.toNat_add]
      show _ = (choices.getD 0 default).offset.toNat + 4
      rw [h4, two_pow_32_eq] at *; omega
  · have hfit' : ¬ (choices.getD 0 default).offset.toNat + 4 ≤ data.size := hfit
    have hc : (decide ((choices.getD 0 default).offset ≤ data.size.toUInt32) &&
        decide (data.size.toUInt32 - (choices.getD 0 default).offset ≥ 4)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, ge_iff_le,
        UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt32.toNat_sub, hsz, h4]
      rw [two_pow_32_eq] at *; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [hs], Or.inr ⟨by omega, rfl, ?_⟩⟩
    rw [cursor_set choices hs]
    exact hsz

/-- An exhausted tape (fewer than four bytes left) draws the word zero. -/
theorem word_exhausted (choices : Array TestChoices) (data : Array UInt8) (fuel : Nat)
    (hs : choices.size = 1) (hd : data.size < 2 ^ 32) (hend : data.size < cursor choices + 4) :
    ∃ choices', word choices data fuel = some (0, choices') ∧ choices'.size = 1 ∧
      cursor choices' = data.size := by
  obtain ⟨w, choices', hw, hs', hcase⟩ := word_total choices data fuel hs hd
  rcases hcase with ⟨hfit, _, _⟩ | ⟨_, hz, hc⟩
  · omega
  · subst hz; exact ⟨choices', hw, hs', hc⟩

/-! ## range -/

/-- `range` in terms of the word it draws: the cursor is the word's, and the
value is `low` plus the word scaled into the width. -/
theorem range_of_word (choices choices' : Array TestChoices) (data : Array UInt8)
    (low high w : UInt32) (fuel : Nat) (hle : low ≤ high)
    (hw : word choices data fuel = some (w, choices')) :
    ∃ v, range choices data low high fuel = some (v, choices') ∧
      v.toNat = low.toNat + w.toNat * (high.toNat - low.toNat + 1) / 2 ^ 32 := by
  have hle' := UInt32.le_iff_toNat_le.mp hle
  have hhigh := UInt32.toNat_lt high
  have hsub : (high - low).toNat = high.toNat - low.toNat := by
    rw [UInt32.toNat_sub]; rw [two_pow_32_eq] at *; omega
  have hn : ((high - low).toUInt64 + 1).toNat = high.toNat - low.toNat + 1 := by
    rw [UInt64.toNat_add, UInt32.toNat_toUInt64, hsub, show (1 : UInt64).toNat = 1 by decide]
    apply Nat.mod_eq_of_lt
    rw [two_pow_32_eq] at hhigh; rw [two_pow_64_eq]; omega
  have hnle : ((high - low).toUInt64 + 1).toNat ≤ 2 ^ 32 := by
    rw [hn]; rw [two_pow_32_eq] at *; omega
  obtain ⟨r, hr, hval⟩ := scale_lt w _ fuel (by rw [hn]; omega) hnle
  obtain ⟨r', hr', hval'⟩ := scale_eq w _ fuel hnle
  rw [hr] at hr'
  cases hr'
  rw [hn] at hval hval'
  refine ⟨low + r, ?_, ?_⟩
  · unfold range
    simp only [hle, hw, hr, decide_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
  · rw [UInt32.toNat_add, ← hval']
    apply Nat.mod_eq_of_lt
    rw [two_pow_32_eq] at *; omega

/-- The main theorem: `range` is total on every tape and its value is inside
`[low, high]` for every tape. -/
theorem range_total (choices : Array TestChoices) (data : Array UInt8) (low high : UInt32)
    (fuel : Nat) (hs : choices.size = 1) (hd : data.size < 2 ^ 32) (hle : low ≤ high) :
    ∃ v choices', range choices data low high fuel = some (v, choices') ∧
      low ≤ v ∧ v ≤ high ∧ choices'.size = 1 := by
  obtain ⟨w, choices', hw, hs', _⟩ := word_total choices data fuel hs hd
  obtain ⟨v, hv, hval⟩ := range_of_word choices choices' data low high w fuel hle hw
  have hle' := UInt32.le_iff_toNat_le.mp hle
  have hlt : w.toNat * (high.toNat - low.toNat + 1) / 2 ^ 32 < high.toNat - low.toNat + 1 := by
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul_of_pos_right (UInt32.toNat_lt w) (by omega)
  refine ⟨v, choices', hv, ?_, ?_, hs'⟩
  · rw [UInt32.le_iff_toNat_le, hval]; omega
  · rw [UInt32.le_iff_toNat_le, hval]; omega

/-- An exhausted tape draws the low end of the range. -/
theorem range_exhausted (choices : Array TestChoices) (data : Array UInt8) (low high : UInt32)
    (fuel : Nat) (hs : choices.size = 1) (hd : data.size < 2 ^ 32) (hle : low ≤ high)
    (hend : data.size < cursor choices + 4) :
    ∃ choices', range choices data low high fuel = some (low, choices') ∧ choices'.size = 1 ∧
      cursor choices' = data.size := by
  obtain ⟨choices', hw, hs', hc⟩ := word_exhausted choices data fuel hs hd hend
  obtain ⟨v, hv, hval⟩ := range_of_word choices choices' data low high 0 fuel hle hw
  have hv' : v = low := by
    apply UInt32.toNat.inj
    rw [hval, show (0 : UInt32).toNat = 0 by decide]
    simp
  subst hv'
  exact ⟨choices', hv, hs', hc⟩

/-- Shrink monotonicity: for one range, a tape position whose word is smaller
draws a value that is no larger. -/
theorem range_mono (c₁ c₂ c₁' c₂' r₁ r₂ : Array TestChoices) (d₁ d₂ : Array UInt8)
    (low high w₁ w₂ v₁ v₂ : UInt32) (fuel₁ fuel₂ : Nat)
    (hw₁ : word c₁ d₁ fuel₁ = some (w₁, c₁')) (hw₂ : word c₂ d₂ fuel₂ = some (w₂, c₂'))
    (hle : w₁ ≤ w₂)
    (hv₁ : range c₁ d₁ low high fuel₁ = some (v₁, r₁))
    (hv₂ : range c₂ d₂ low high fuel₂ = some (v₂, r₂)) : v₁ ≤ v₂ := by
  have hlh : low ≤ high := by
    unfold range at hv₁
    by_cases h : low ≤ high
    · exact h
    · simp [h] at hv₁
  obtain ⟨u₁, hu₁, val₁⟩ := range_of_word c₁ c₁' d₁ low high w₁ fuel₁ hlh hw₁
  obtain ⟨u₂, hu₂, val₂⟩ := range_of_word c₂ c₂' d₂ low high w₂ fuel₂ hlh hw₂
  rw [hv₁] at hu₁
  rw [hv₂] at hu₂
  cases hu₁
  cases hu₂
  rw [UInt32.le_iff_toNat_le, val₁, val₂]
  exact Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ (UInt32.le_iff_toNat_le.mp hle))) _

/-! ## chance, budget -/

theorem chance_of_range (choices choices' : Array TestChoices) (data : Array UInt8)
    (num den v : UInt32) (fuel : Nat) (hden : 0 < den) (hnum : num ≤ den)
    (hv : range choices data 0 (den - 1) fuel = some (v, choices')) :
    chance choices data num den fuel = some (decide (v ≥ den - num), choices') := by
  unfold chance
  have hden' : den > 0 := hden
  simp only [hden', hnum, decide_true, Bool.and_self, ↓reduceIte, hv, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]

/-- A zero numerator is never true, on every tape. -/
theorem chance_never (choices : Array TestChoices) (data : Array UInt8) (den : UInt32)
    (fuel : Nat) (hs : choices.size = 1) (hd : data.size < 2 ^ 32) (hden : 0 < den) :
    ∃ choices', chance choices data 0 den fuel = some (false, choices') ∧ choices'.size = 1 := by
  have hpos := UInt32.lt_iff_toNat_lt.mp hden
  rw [show (0 : UInt32).toNat = 0 by decide] at hpos
  have h0 : (0 : UInt32) ≤ den - 1 := by
    rw [UInt32.le_iff_toNat_le, show (0 : UInt32).toNat = 0 by decide]; exact Nat.zero_le _
  obtain ⟨v, choices', hv, _, hhi, hs'⟩ := range_total choices data 0 (den - 1) fuel hs hd h0
  refine ⟨choices', ?_, hs'⟩
  rw [chance_of_range choices choices' data 0 den v fuel hden
    (by rw [UInt32.le_iff_toNat_le, show (0 : UInt32).toNat = 0 by decide]; exact Nat.zero_le _) hv]
  have hhi' := UInt32.le_iff_toNat_le.mp hhi
  have hden1 : (den - 1).toNat = den.toNat - 1 := by
    have := UInt32.toNat_lt den
    rw [UInt32.toNat_sub, show (1 : UInt32).toNat = 1 by decide]
    rw [two_pow_32_eq] at *; omega
  have hfalse : ¬ v ≥ den - 0 := by
    rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_sub, show (0 : UInt32).toNat = 0 by decide]
    have := UInt32.toNat_lt den
    rw [two_pow_32_eq] at *; omega
  simp only [hfalse, decide_false]

/-- A numerator equal to the denominator is always true, on every tape. -/
theorem chance_always (choices : Array TestChoices) (data : Array UInt8) (den : UInt32)
    (fuel : Nat) (hs : choices.size = 1) (hd : data.size < 2 ^ 32) (hden : 0 < den) :
    ∃ choices', chance choices data den den fuel = some (true, choices') ∧ choices'.size = 1 := by
  have h0 : (0 : UInt32) ≤ den - 1 := by
    rw [UInt32.le_iff_toNat_le, show (0 : UInt32).toNat = 0 by decide]; exact Nat.zero_le _
  obtain ⟨v, choices', hv, _, _, hs'⟩ := range_total choices data 0 (den - 1) fuel hs hd h0
  refine ⟨choices', ?_, hs'⟩
  rw [chance_of_range choices choices' data den den v fuel hden (UInt32.le_refl den) hv]
  have htrue : v ≥ den - den := by
    rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.sub_self, show (0 : UInt32).toNat = 0 by decide]
    exact Nat.zero_le _
  simp only [htrue, decide_true]

/-- `budget` draws nothing and never exceeds its maximum. -/
theorem budget_le (choices choices' : Array TestChoices) (data : Array UInt8)
    (unit max r : UInt32) (fuel : Nat)
    (h : budget choices data unit max fuel = some (r, choices')) :
    r ≤ max ∧ choices' = choices := by
  unfold budget at h
  split at h
  · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨hr, hc⟩ := h
    refine ⟨?_, hc.symm⟩
    have hmin : ∀ left : UInt32, (if decide (left < max) = true then left else max) ≤ max := by
      intro left
      split
      · rename_i hlt
        exact UInt32.le_of_lt (of_decide_eq_true hlt)
      · exact UInt32.le_refl max
    rw [← hr]
    exact hmin _
  · simp at h

end Oak.Stdlib.TestingProperty
