import Oak.Stdlib.TimeComponentLaws
import Std.Tactic.BVDecide

/-! # Signed ISO component reconstruction
Unsigned magnitudes preserve signed minima. The proof relates the signed
interpretation of a word to its unsigned value on both sides of the sign bit.
-/
namespace Oak.Stdlib.Time
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def signed_time_component (negative : Bool) (n : UInt64) : Int64 :=
  (if negative then 0-n else n).toInt64

def signed_calendar_component (negative : Bool) (n : UInt64) : Int32 :=
  (if negative then 0-n else n).toUInt32.toInt32

/-- The unsigned magnitude has the expected integer value, and reapplying the
    shared sign restores the original bit pattern, including the signed minimum. -/
private theorem magnitude_value (n : Int64) (negative : Bool)
    (hn : negative = true → n ≤ 0) (hp : negative = false → 0 ≤ n) :
    let m := if n < 0 then 0-n.toUInt64 else n.toUInt64
    (if negative then 0-m else m) = n.toUInt64 ∧
    (m.toNat : Int) = if negative then -n.toInt else n.toInt := by
  have raw := BitVec.toInt_eq_toNat_cond n.toBitVec
  change n.toInt = if 2 * n.toUInt64.toNat < 2^64
    then (n.toUInt64.toNat : Int) else (n.toUInt64.toNat : Int) - 2^64 at raw
  have bound : n.toUInt64.toNat < 2^64 := n.toUInt64.toNat_lt
  dsimp only
  cases negative <;> by_cases hs : n < 0 <;> simp [hs]
  all_goals simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le] at hn hp hs
  all_goals
    split at raw <;>
      (try simp only [← UInt64.toNat_inj, UInt64.toNat_neg, UInt64.size]) <;> omega

/-- Reapply the parser's shared sign to one time component. -/
theorem magnitude_time_with_sign (n : Int64) (negative : Bool) (fuel : Nat)
    (hn : negative = true → n ≤ 0) (hp : negative = false → 0 ≤ n) :
    ∃ m, magnitude_i64 n fuel = some m ∧
      m ≤ (if negative then 9223372036854775808 else 9223372036854775807) ∧
      signed_time_component negative m = n := by
  refine ⟨if n < 0 then 0-n.toUInt64 else n.toUInt64, by simp [magnitude_i64], ?_⟩
  obtain ⟨bits, value⟩ := magnitude_value n negative hn hp
  constructor
  · have lo := n.le_toInt
    have hi := n.toInt_lt
    cases negative <;> simp [UInt64.le_iff_toNat_le] at value ⊢ <;> omega
  · exact congrArg UInt64.toInt64 bits

/-- Narrow the restored sign-extended calendar component to its original width. -/
theorem magnitude_calendar_with_sign (n : Int32) (negative : Bool) (fuel : Nat)
    (hn : negative = true → n ≤ 0) (hp : negative = false → 0 ≤ n) :
    ∃ m, magnitude_i64 n.toInt64 fuel = some m ∧
      m ≤ (if negative then 2147483648 else 2147483647) ∧
      signed_calendar_component negative m = n := by
  refine ⟨if n.toInt64 < 0 then 0-n.toInt64.toUInt64 else n.toInt64.toUInt64,
    by simp [magnitude_i64], ?_⟩
  have hn64 : negative = true → n.toInt64 ≤ 0 := by
    simpa [Int32.le_iff_toInt_le, Int64.le_iff_toInt_le] using hn
  have hp64 : negative = false → 0 ≤ n.toInt64 := by
    simpa [Int32.le_iff_toInt_le, Int64.le_iff_toInt_le] using hp
  obtain ⟨bits, value⟩ := magnitude_value n.toInt64 negative hn64 hp64
  constructor
  · have lo := n.le_toInt
    have hi := n.toInt_lt
    cases negative <;> simp [UInt64.le_iff_toNat_le] at value ⊢ <;> omega
  · unfold signed_calendar_component
    rw [bits]
    apply Int32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, hi, show i < 64 by omega]

theorem magnitude_i64_roundtrip (n : Int64) (fuel : Nat) :
    ∃ m, magnitude_i64 n fuel = some m ∧
      m ≤ (if n < 0 then 9223372036854775808 else 9223372036854775807) ∧
      signed_time_component (decide (n < 0)) m = n := by
  simpa using magnitude_time_with_sign n (decide (n < 0)) fuel
    (by simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega)
    (by simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le])

theorem magnitude_i32_roundtrip (n : Int32) (fuel : Nat) :
    ∃ m, magnitude_i64 n.toInt64 fuel = some m ∧
      m ≤ (if n < 0 then 2147483648 else 2147483647) ∧
      signed_calendar_component (decide (n < 0)) m = n := by
  simpa using magnitude_calendar_with_sign n (decide (n < 0)) fuel
    (by simp [Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le]; omega)
    (by simp [Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le])

/-- Unit splitting is exact in unbounded arithmetic, for every UInt64. -/
theorem duration_units_reconstruct (n : UInt64) :
    (n/3600000000000).toNat*3600000000000 +
      ((n/60000000000)%60).toNat*60000000000 +
      ((n/1000000000)%60).toNat*1000000000 + (n%1000000000).toNat = n.toNat := by
  simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat]
  have h0 := Nat.mod_add_div n.toNat 1000000000
  have h1 := Nat.mod_add_div (n.toNat/1000000000) 60
  have h2 := Nat.mod_add_div (n.toNat/60000000000) 60
  simp [Nat.div_div_eq_div_mul] at h0 h1 h2 ⊢
  omega

/-- Every formatter unit accumulation fits under the original magnitude. -/
theorem duration_units_fit (n : UInt64) :
    (n/3600000000000).toNat*3600000000000 ≤ n.toNat ∧
    (n/3600000000000).toNat*3600000000000 + ((n/60000000000)%60).toNat*60000000000 ≤ n.toNat ∧
    (n/3600000000000).toNat*3600000000000 + ((n/60000000000)%60).toNat*60000000000 +
      ((n/1000000000)%60).toNat*1000000000 ≤ n.toNat := by
  have h := duration_units_reconstruct n
  omega


end Oak.Stdlib.Time
