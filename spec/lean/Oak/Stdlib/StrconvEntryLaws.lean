import Oak.Stdlib.StrconvHexLaws

/-!
# Oak.Stdlib.StrconvEntryLaws — the scan entry points

Each public `scan_*` is the shared engine at its type's bound. These
theorems name every entry point, so the scanner contracts of
`StrconvScanLaws.lean` and `StrconvHexLaws.lean` are statements about the
exported functions and not only about the private engine.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- `scan_u64` terminates on every input and satisfies the scan contract
with bound `18446744073709551615`. -/
theorem scan_u64_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_u64 src start fuel = some r ∧ Scanned src start.toNat 18446744073709551615 r := by
  obtain ⟨r, hr, hs⟩ := scan_decimal_spec src start 1844674407370955161 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_u64
  simp only [hr]

/-- `scan_u32` terminates on every input and satisfies the scan contract
with bound `4294967295`. -/
theorem scan_u32_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_u32 src start fuel = some r ∧ Scanned src start.toNat 4294967295 r := by
  obtain ⟨r, hr, hs⟩ := scan_decimal_spec src start 429496729 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_u32
  simp only [hr]

/-- `scan_u16` terminates on every input and satisfies the scan contract
with bound `65535`. -/
theorem scan_u16_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_u16 src start fuel = some r ∧ Scanned src start.toNat 65535 r := by
  obtain ⟨r, hr, hs⟩ := scan_decimal_spec src start 6553 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_u16
  simp only [hr]

/-- `scan_u8` terminates on every input and satisfies the scan contract
with bound `255`. -/
theorem scan_u8_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_u8 src start fuel = some r ∧ Scanned src start.toNat 255 r := by
  obtain ⟨r, hr, hs⟩ := scan_decimal_spec src start 25 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_u8
  simp only [hr]

/-- `scan_hex_u64` terminates on every input and satisfies the hexadecimal
scan contract with bound `18446744073709551615`. -/
theorem scan_hex_u64_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_hex_u64 src start fuel = some r ∧ ScannedHex src start.toNat 18446744073709551615 r := by
  obtain ⟨r, hr, hs⟩ := scan_hex_spec src start 18446744073709551615 fuel hsize (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_hex_u64
  simp only [hr]

/-- `scan_hex_u32` terminates on every input and satisfies the hexadecimal
scan contract with bound `4294967295`. -/
theorem scan_hex_u32_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_hex_u32 src start fuel = some r ∧ ScannedHex src start.toNat 4294967295 r := by
  obtain ⟨r, hr, hs⟩ := scan_hex_spec src start 4294967295 fuel hsize (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_hex_u32
  simp only [hr]

/-- `scan_hex_u16` terminates on every input and satisfies the hexadecimal
scan contract with bound `65535`. -/
theorem scan_hex_u16_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_hex_u16 src start fuel = some r ∧ ScannedHex src start.toNat 65535 r := by
  obtain ⟨r, hr, hs⟩ := scan_hex_spec src start 65535 fuel hsize (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_hex_u16
  simp only [hr]

/-- `scan_hex_u8` terminates on every input and satisfies the hexadecimal
scan contract with bound `255`. -/
theorem scan_hex_u8_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r, scan_hex_u8 src start fuel = some r ∧ ScannedHex src start.toNat 255 r := by
  obtain ⟨r, hr, hs⟩ := scan_hex_spec src start 255 fuel hsize (by decide) hfuel
  refine ⟨r, ?_, hs⟩
  unfold scan_hex_u8
  simp only [hr]

/-- The signed scan engine at any start: after a `-` it is the unsigned scan
of the following bytes under the larger bound with the value negated in
`u64`; otherwise it is the unsigned scan under the smaller bound. -/
theorem scan_signed_spec (src : Array UInt8) (start : UInt32) (cut : UInt64) (fuel : Nat)
    (hsize : src.size < 4294967296) (hbound : cut.toNat * 10 + 8 < 18446744073709551616)
    (hfuel : src.size < fuel) :
    ∃ r m, scan_signed src start cut fuel = some r ∧
      ((start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src (start + 1).toNat (cut.toNat * 10 + 8) m ∧
          r = { value := 0 - m.value, end_ := m.end_, state := m.state }) ∧
      (¬ (start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src start.toNat (cut.toNat * 10 + 7) m ∧ r = m) := by
  have hn := size_toUInt32_toNat src hsize
  by_cases hneg : start.toNat < src.size ∧ src.getD start.toNat 0 = 45
  · obtain ⟨m, hm, hs⟩ := scan_decimal_spec src (start + 1) cut 8 fuel hsize (by decide)
      (by change cut.toNat * 10 + 8 < _; exact hbound) hfuel
    have hlt : start < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by rw [hn]; exact hneg.1)
    refine ⟨{ value := 0 - m.value, end_ := m.end_, state := m.state }, m, ?_, fun _ => ⟨hs, rfl⟩,
      fun h => absurd hneg h⟩
    unfold scan_signed
    simp only [bind, pure, Option.bind, hlt, decide_true, Bool.true_and, hneg.2, beq_self_eq_true, ite_true, hm]
  · obtain ⟨m, hm, hs⟩ := scan_decimal_spec src start cut 7 fuel hsize (by decide)
      (by change cut.toNat * 10 + 7 < _; omega) hfuel
    have hcond : ((decide (start < src.size.toUInt32)) && (src.getD start.toNat 0 == 45)) = false := by
      cases hx : ((decide (start < src.size.toUInt32)) && (src.getD start.toNat 0 == 45))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
        have := UInt32.lt_iff_toNat_lt.mp hx.1
        rw [hn] at this
        exact hneg ⟨this, hx.2⟩
    refine ⟨m, m, ?_, fun h => absurd h hneg, fun _ => ⟨hs, rfl⟩⟩
    unfold scan_signed
    simp only [bind, pure, Option.bind, hcond, Bool.false_eq_true, ite_false, hm]

/-- `scan_i64` is the signed engine at the bounds of `i64`, its value read
as `i64` bits. -/
theorem scan_i64_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r m, scan_signed src start 922337203685477580 fuel = some r ∧
      scan_i64 src start fuel = some { value := r.value.toInt64, end_ := r.end_, state := r.state } ∧
      ((start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src (start + 1).toNat (922337203685477580 * 10 + 8) m ∧
          r = { value := 0 - m.value, end_ := m.end_, state := m.state }) ∧
      (¬ (start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src start.toNat (922337203685477580 * 10 + 7) m ∧ r = m) := by
  obtain ⟨r, m, hr, hneg, hpos⟩ := scan_signed_spec src start 922337203685477580 fuel hsize (by decide) hfuel
  refine ⟨r, m, hr, ?_, hneg, hpos⟩
  unfold scan_i64
  simp only [bind, pure, Option.bind, hr]

/-- `scan_i32` is the signed engine at the bounds of `i32`, its value read
as `i64` bits. -/
theorem scan_i32_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r m, scan_signed src start 214748364 fuel = some r ∧
      scan_i32 src start fuel = some { value := r.value.toInt64, end_ := r.end_, state := r.state } ∧
      ((start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src (start + 1).toNat (214748364 * 10 + 8) m ∧
          r = { value := 0 - m.value, end_ := m.end_, state := m.state }) ∧
      (¬ (start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src start.toNat (214748364 * 10 + 7) m ∧ r = m) := by
  obtain ⟨r, m, hr, hneg, hpos⟩ := scan_signed_spec src start 214748364 fuel hsize (by decide) hfuel
  refine ⟨r, m, hr, ?_, hneg, hpos⟩
  unfold scan_i32
  simp only [bind, pure, Option.bind, hr]

/-- `scan_i16` is the signed engine at the bounds of `i16`, its value read
as `i64` bits. -/
theorem scan_i16_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r m, scan_signed src start 3276 fuel = some r ∧
      scan_i16 src start fuel = some { value := r.value.toInt64, end_ := r.end_, state := r.state } ∧
      ((start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src (start + 1).toNat (3276 * 10 + 8) m ∧
          r = { value := 0 - m.value, end_ := m.end_, state := m.state }) ∧
      (¬ (start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src start.toNat (3276 * 10 + 7) m ∧ r = m) := by
  obtain ⟨r, m, hr, hneg, hpos⟩ := scan_signed_spec src start 3276 fuel hsize (by decide) hfuel
  refine ⟨r, m, hr, ?_, hneg, hpos⟩
  unfold scan_i16
  simp only [bind, pure, Option.bind, hr]

/-- `scan_i8` is the signed engine at the bounds of `i8`, its value read
as `i64` bits. -/
theorem scan_i8_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ r m, scan_signed src start 12 fuel = some r ∧
      scan_i8 src start fuel = some { value := r.value.toInt64, end_ := r.end_, state := r.state } ∧
      ((start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src (start + 1).toNat (12 * 10 + 8) m ∧
          r = { value := 0 - m.value, end_ := m.end_, state := m.state }) ∧
      (¬ (start.toNat < src.size ∧ src.getD start.toNat 0 = 45) →
        Scanned src start.toNat (12 * 10 + 7) m ∧ r = m) := by
  obtain ⟨r, m, hr, hneg, hpos⟩ := scan_signed_spec src start 12 fuel hsize (by decide) hfuel
  refine ⟨r, m, hr, ?_, hneg, hpos⟩
  unfold scan_i8
  simp only [bind, pure, Option.bind, hr]

end Oak.Stdlib.Strconv
