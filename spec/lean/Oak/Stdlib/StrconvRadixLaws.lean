import Oak.Stdlib.StrconvDecimalLaws

/-!
# Oak.Stdlib.StrconvRadixLaws — hexadecimal and binary formatting

The power-of-two formatters share one engine, `format_radix`, parameterized
by the shift `s`, the mask `2 ^ s - 1`, and a symbol table. The laws are
proved once for every `1 ≤ s ≤ 32` and then read off for the hexadecimal
(`s = 4`) and binary (`s = 1`) entry points of every width.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The symbol of the base-`2 ^ s` digit of `v` with weight `(2 ^ s) ^ p`. -/
def radix_byte (symbols : Array UInt8) (s v p : Nat) : UInt8 :=
  symbols.getD (v / (2 ^ s) ^ p % 2 ^ s) 0

/-- The radix writer's loop invariant: `dst` has the size of `orig`, holds
the symbols of the digits of `v` with weights below `(2 ^ s) ^ (e - a)` in
`[a, e)`, and is unchanged everywhere else. -/
def RadixWritten (symbols orig dst : Array UInt8) (s v e a : Nat) : Prop :=
  dst.size = orig.size ∧ a ≤ e ∧ e ≤ orig.size ∧
  (∀ j, a ≤ j → j < e → dst.getD j 0 = radix_byte symbols s v (e - 1 - j)) ∧
  (∀ j, j < a ∨ e ≤ j → dst[j]? = orig[j]?)

theorem radix_written_start (symbols orig : Array UInt8) (s v e : Nat) (h : e ≤ orig.size) :
    RadixWritten symbols orig orig s v e e :=
  ⟨rfl, Nat.le_refl _, h, fun j h1 h2 => by omega, fun _ _ => rfl⟩

theorem radix_written_one {symbols orig dst : Array UInt8} {s v e a : Nat}
    (h : RadixWritten symbols orig dst s v e a) (ha : 1 ≤ a) :
    RadixWritten symbols orig (dst.setIfInBounds (a - 1) (radix_byte symbols s v (e - a))) s v e (a - 1) := by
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

/-- Dividing by a higher power keeps a zero quotient zero. -/
theorem div_pow_zero_mono (v b m n : Nat) (hb : 0 < b) (h : v / b ^ m = 0) (hmn : m ≤ n) : v / b ^ n = 0 := by
  have hpos : 0 < b ^ m := Nat.pow_pos hb
  have hlt : v < b ^ m := by
    rcases Nat.lt_or_ge v (b ^ m) with h1 | h1
    · exact h1
    · have := Nat.div_pos h1 hpos
      omega
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right hb hmn))

theorem div_pow_succ (v b k : Nat) : v / b ^ k / b = v / b ^ (k + 1) := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem shift_toNat (rest shift : UInt64) (s : Nat) (hs : shift.toNat = s) (hs64 : s < 64) :
    (rest >>> shift).toNat = rest.toNat / 2 ^ s := by
  rw [UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]
  congr 2
  exact Nat.mod_eq_of_lt hs64

theorem half_bound (r s : Nat) (hs : 1 ≤ s) : r / 2 ^ s ≤ r / 2 := by
  have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  rw [h2, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_self _ _

/-- The digit-count loop: the count stays the number of shifts applied, and
on exit the remaining value is zero. -/
theorem radix_len_loop (v s : Nat) (shift : UInt64) (hs : shift.toNat = s) (hs1 : 1 ≤ s) (hs64 : s < 64) :
    ∀ (fuel : Nat) (count : UInt32) (rest : UInt64),
      rest.toNat = v / (2 ^ s) ^ count.toNat → rest.toNat < 2 ^ (64 - count.toNat) →
      1 ≤ count.toNat → count.toNat ≤ 64 → (count.toNat = 1 ∨ v / (2 ^ s) ^ (count.toNat - 1) ≠ 0) →
      64 - count.toNat < fuel →
      ∃ c r, radix_len.loop1 shift count rest fuel = some (c, r) ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 64 ∧
        v / (2 ^ s) ^ c.toNat = 0 ∧ (c.toNat = 1 ∨ v / (2 ^ s) ^ (c.toNat - 1) ≠ 0) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro count rest hq hlt h1 hc64 hlow hf
    unfold radix_len.loop1
    by_cases hz : rest = 0
    · have hzn : rest.toNat = 0 := by rw [hz]; rfl
      simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false, pure]
      exact ⟨count, 0, rfl, h1, hc64, by rw [← hq, hzn], hlow⟩
    · have hnz : rest.toNat ≠ 0 := fun h => hz (UInt64.toNat_inj.mp (by rw [h]; rfl))
      have hc63 : count.toNat ≤ 63 := by
        rcases Nat.lt_or_ge 63 count.toNat with h | h
        · have : 64 - count.toNat = 0 := by omega
          rw [this] at hlt
          omega
        · exact h
      have hnext : (count + 1).toNat = count.toNat + 1 := by
        rw [UInt32.toNat_add]
        exact Nat.mod_eq_of_lt (by change count.toNat + 1 < 4294967296; omega)
      have hsh := shift_toNat rest shift s hs hs64
      have hne : (rest != 0) = true := by simpa using hz
      have hi := ih (count + 1) (rest >>> shift)
        (by rw [hsh, hq, hnext, div_pow_succ])
        (by
          rw [hsh, hnext]
          have hb := half_bound rest.toNat s hs1
          have hp : 2 ^ (64 - count.toNat) = 2 * 2 ^ (64 - (count.toNat + 1)) := by
            rw [← Nat.pow_succ']
            congr 1
            omega
          rw [hp] at hlt
          omega)
        (by rw [hnext]; omega)
        (by rw [hnext]; omega)
        (by
          rw [hnext]
          right
          have : count.toNat + 1 - 1 = count.toNat := by omega
          rw [this, ← hq]
          exact hnz)
        (by rw [hnext]; omega)
      simp only [hne, ite_true]
      exact hi

/-- `radix_len` is the exact base-`2 ^ s` digit count, 1 through 64. -/
theorem radix_len_spec (value shift : UInt64) (s fuel : Nat) (hs : shift.toNat = s) (hs1 : 1 ≤ s)
    (hs64 : s < 64) (hfuel : 65 ≤ fuel) :
    ∃ c : UInt32, radix_len value shift fuel = some c ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 64 ∧
      value.toNat / (2 ^ s) ^ c.toNat = 0 ∧ (c.toNat = 1 ∨ value.toNat / (2 ^ s) ^ (c.toNat - 1) ≠ 0) := by
  have hsh := shift_toNat value shift s hs hs64
  have hv := value.toNat_lt
  obtain ⟨c, r, hloop, h1, h64, hz, hlow⟩ := radix_len_loop value.toNat s shift hs hs1 hs64 fuel 1 (value >>> shift)
    (by rw [hsh]; change _ = value.toNat / (2 ^ s) ^ 1; rw [Nat.pow_one])
    (by
      rw [hsh]
      have hb := half_bound value.toNat s hs1
      change value.toNat / 2 ^ s < 2 ^ 63
      omega)
    (by decide) (by decide) (Or.inl rfl) (by change 64 - 1 < fuel; omega)
  refine ⟨c, ?_, h1, h64, hz, hlow⟩
  unfold radix_len
  simp only [bind, pure, Option.bind, hloop]

/-- The radix write loop extends the written run one digit at a time and
stops exactly when the run is the whole numeral. -/
theorem write_radix_loop (symbols orig : Array UInt8) (v s e c : Nat) (shift mask : UInt64)
    (hs : shift.toNat = s) (hs1 : 1 ≤ s) (hs32 : s ≤ 32) (hmask : mask.toNat = 2 ^ s - 1)
    (hz : v / (2 ^ s) ^ c = 0) (hlow : c = 1 ∨ v / (2 ^ s) ^ (c - 1) ≠ 0) (hc1 : 1 ≤ c)
    (hce : c ≤ e) (he : e < 4294967296) :
    ∀ (fuel : Nat) (dst : Array UInt8) (at_ : UInt32) (rest : UInt64) (more : Bool),
      RadixWritten symbols orig dst s v e at_.toNat →
      (more = true → e - at_.toNat < c ∧ rest.toNat = v / (2 ^ s) ^ (e - at_.toNat)) →
      (more = false → at_.toNat = e - c) →
      0 < fuel → (more = true → c - (e - at_.toNat) < fuel) →
      ∃ out at' rest' more', write_radix.loop1 dst shift mask symbols at_ rest more fuel = some (out, at', rest', more') ∧
        RadixWritten symbols orig out s v e (e - c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro dst at_ rest more hw hmore hdone _ hfuel
    unfold write_radix.loop1
    cases more with
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure]
      refine ⟨dst, at_, rest, false, rfl, ?_⟩
      rw [← hdone rfl]
      exact hw
    | true =>
      obtain ⟨hk, hq⟩ := hmore rfl
      have hf := hfuel rfl
      have hae := hw.2.1
      have hb2 : 0 < 2 ^ s := Nat.pow_pos (by omega)
      have hat : (at_ - 1).toNat = at_.toNat - 1 := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have hdigit : ((rest &&& mask).toUInt32).toNat = rest.toNat % 2 ^ s := by
        rw [UInt64.toNat_toUInt32, UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
        have hlt : rest.toNat % 2 ^ s < 2 ^ s := Nat.mod_lt _ hb2
        have hle : 2 ^ s ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hs32
        exact Nat.mod_eq_of_lt (by omega)
      have hsym : symbols.getD ((rest &&& mask).toUInt32).toNat 0 = radix_byte symbols s v (e - at_.toNat) := by
        rw [hdigit, radix_byte, hq]
      have hsh := shift_toNat rest shift s hs (by omega)
      have hq' : (rest >>> shift).toNat = v / (2 ^ s) ^ (e - at_.toNat + 1) := by
        rw [hsh, hq, div_pow_succ]
      have hstep := radix_written_one hw (by omega : 1 ≤ at_.toNat)
      have hi := ih (dst.setIfInBounds (at_.toNat - 1) (radix_byte symbols s v (e - at_.toNat))) (at_ - 1)
        (rest >>> shift) (rest >>> shift != 0)
        (by rw [hat]; exact hstep)
        (by
          intro hm
          have hnz : (rest >>> shift).toNat ≠ 0 := by
            intro h0
            have : rest >>> shift = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
            simp [this] at hm
          rw [hat]
          have hk1 : e - (at_.toNat - 1) = e - at_.toNat + 1 := by omega
          rw [hk1]
          refine ⟨?_, hq'⟩
          rcases Nat.lt_or_ge (e - at_.toNat + 1) c with h | h
          · exact h
          · exact absurd (by rw [hq']; exact div_pow_zero_mono v (2 ^ s) c _ hb2 hz h) hnz)
        (by
          intro hm
          have h0 : (rest >>> shift).toNat = 0 := by
            have : rest >>> shift = 0 := by simpa using hm
            rw [this]; rfl
          rw [hq'] at h0
          rw [hat]
          rcases hlow with hl | hl
          · omega
          · rcases Nat.lt_or_ge (e - at_.toNat + 1) c with h | h
            · exact absurd (div_pow_zero_mono v (2 ^ s) _ (c - 1) hb2 h0 (by omega)) hl
            · omega)
        (by omega)
        (by intro _; rw [hat]; omega)
      simp only [ite_true, hat, hsym]
      exact hi

/-- The complete behavior of `format_radix` for a shift `s`, mask
`2 ^ s - 1`, and symbol table. With `c` the exact digit count: when `c` bytes
fit at `offset` the result is `Ok c`, the destination holds exactly the
digits' symbols there and its former contents elsewhere; otherwise the
result is `BufferTooSmall` and the destination is the input destination. -/
theorem format_radix_exact (dst symbols : Array UInt8) (offset : UInt32) (value shift mask : UInt64)
    (s fuel : Nat) (hs : shift.toNat = s) (hs1 : 1 ≤ s) (hs32 : s ≤ 32) (hmask : mask.toNat = 2 ^ s - 1)
    (hfuel : 66 ≤ fuel) (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, radix_len value shift fuel = some c ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 64 ∧
      value.toNat / (2 ^ s) ^ c.toNat = 0 ∧ (c.toNat = 1 ∨ value.toNat / (2 ^ s) ^ (c.toNat - 1) ≠ 0) ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_radix dst offset value shift mask symbols fuel = some (Result_u32_FormatError.Ok c, out) ∧
          RadixWritten symbols dst out s value.toNat (offset.toNat + c.toNat) offset.toNat) ∧
      (dst.size < offset.toNat + c.toNat →
        format_radix dst offset value shift mask symbols fuel =
          some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨c, hc, h1, h64, hz, hlow⟩ := radix_len_spec value shift s fuel hs hs1 (by omega) (by omega)
  have hn := size_toUInt32_toNat dst hsize
  refine ⟨c, hc, h1, h64, hz, hlow, ?_, ?_⟩
  · intro hfit
    have ho : offset ≤ dst.size.toUInt32 := UInt32.le_iff_toNat_le.mpr (by rw [hn]; omega)
    have hcnt : c ≤ dst.size.toUInt32 - offset := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ ho, hn]; omega
    have hend : (offset + c).toNat = offset.toNat + c.toNat := by
      rw [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨out, at', rest', more', hloop, hw⟩ := write_radix_loop symbols dst value.toNat s
      (offset.toNat + c.toNat) c.toNat shift mask hs hs1 hs32 hmask hz hlow h1 (by omega) (by omega)
      fuel dst (offset + c) value true
      (by rw [hend]; exact radix_written_start symbols dst s _ _ hfit)
      (by intro _; rw [hend]; refine ⟨by omega, ?_⟩; rw [Nat.sub_self, Nat.pow_zero, Nat.div_one])
      (by intro h; cases h) (by omega) (by intro _; rw [hend]; omega)
    have he : offset.toNat + c.toNat - c.toNat = offset.toNat := by omega
    rw [he] at hw
    refine ⟨out, ?_, hw⟩
    unfold format_radix write_radix
    simp only [bind, pure, Option.bind, hc, ho, hcnt, decide_true, Bool.and_self, ite_true, hloop]
  · intro hsmall
    unfold format_radix
    by_cases ho : offset ≤ dst.size.toUInt32
    · have hcnt : ¬ (c ≤ dst.size.toUInt32 - offset) := by
        rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ ho, hn]
        have := UInt32.le_iff_toNat_le.mp ho
        rw [hn] at this
        omega
      simp only [bind, pure, Option.bind, hc, ho, hcnt, decide_true, decide_false, Bool.and_false,
        Bool.false_eq_true, ite_false]
    · simp only [bind, pure, Option.bind, hc, ho, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- What a successful `format_radix` leaves behind, read off the invariant. -/
theorem format_radix_written {symbols dst out : Array UInt8} {s v o c : Nat}
    (h : RadixWritten symbols dst out s v (o + c) o) :
    out.size = dst.size ∧
      (∀ j, j < c → out.getD (o + j) 0 = radix_byte symbols s v (c - 1 - j)) ∧
      (∀ k, k < o ∨ o + c ≤ k → out[k]? = dst[k]?) := by
  obtain ⟨hs, _, _, hd, hf⟩ := h
  refine ⟨hs, ?_, hf⟩
  intro j hj
  have := hd (o + j) (by omega) (by omega)
  rw [this]
  congr 1
  omega

/-- A value below `(2 ^ s) ^ m` has at most `m` digits. -/
theorem radix_count_bound (v s c m : Nat) (hv : v < (2 ^ s) ^ m)
    (hlow : c = 1 ∨ v / (2 ^ s) ^ (c - 1) ≠ 0) (hm : 1 ≤ m) : c ≤ m := by
  rcases hlow with h | h
  · omega
  · rcases Nat.lt_or_ge m c with hlt | hge
    · have hb2 : 0 < 2 ^ s := Nat.pow_pos (by omega)
      exact absurd (div_pow_zero_mono v (2 ^ s) m (c - 1) hb2 (Nat.div_eq_of_lt hv) (by omega)) h
    · exact hge

end Oak.Stdlib.Strconv
