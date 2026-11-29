import Oak.Stdlib.BitsetExtracted

/-!
# Oak.Stdlib.BitsetLaws — laws of the extracted `bitset` package

`BitsetExtracted.lean` is generated from `stdlib/bitset.oak`. These theorems
are therefore about the implementation compiled by Oak, subject to the
extractor/compiler correspondence described by `docs/spec/95-extraction.md`.
-/

namespace Oak.Stdlib.Bitset

private def required (bits : UInt32) : UInt32 :=
  if bits % 8 = 0 then bits / 8 else bits / 8 + 1

/-- Zero logical bits require no backing bytes. -/
theorem storage_bytes_zero (fuel : Nat) :
    storage_bytes 0 fuel = some 0 := by
  simp [storage_bytes]

/-- The largest logical bit count still has a representable byte count. -/
theorem storage_bytes_max (fuel : Nat) :
    storage_bytes 4294967295 fuel = some 536870912 := by
  simp [storage_bytes]

/-- Insufficient storage takes precedence over the index error and a failed
set returns every backing byte unchanged. -/
theorem set_short_atomic (storage : Array UInt8) (bits index : UInt32)
    (value : Bool) (fuel : Nat)
    (h : storage.size.toUInt32 < required bits) :
    set storage bits index value fuel =
      some (.Err .StorageTooSmall, storage) := by
  have h' : storage.size.toUInt32 <
      (if bits % 8 = 0 then bits / 8 else bits / 8 + 1) := by
    simpa [required] using h
  simp [set, storage_bytes, h']

/-- A read from insufficient storage reports the capacity error before
attempting to form or access the requested byte index. -/
theorem contains_short (storage : Array UInt8) (bits index : UInt32)
    (fuel : Nat) (h : storage.size.toUInt32 < required bits) :
    contains storage bits index fuel = some (.Err .StorageTooSmall) := by
  have h' : storage.size.toUInt32 <
      (if bits % 8 = 0 then bits / 8 else bits / 8 + 1) := by
    simpa [required] using h
  simp [contains, storage_bytes, h']

/-- Counting rejects insufficient storage before entering its loop, for every
fuel budget. -/
theorem count_short (storage : Array UInt8) (bits : UInt32) (fuel : Nat)
    (h : storage.size.toUInt32 < required bits) :
    count_ones storage bits fuel = some (.Err .StorageTooSmall) := by
  have h' : storage.size.toUInt32 <
      (if bits % 8 = 0 then bits / 8 else bits / 8 + 1) := by
    simpa [required] using h
  simp [count_ones, storage_bytes, h']

/-- With sufficient storage, an out-of-domain set reports the range error and
returns every backing byte unchanged. -/
theorem set_out_of_range_atomic (storage : Array UInt8) (bits index : UInt32)
    (value : Bool) (fuel : Nat)
    (hstorage : ¬ storage.size.toUInt32 < required bits)
    (hindex : index ≥ bits) :
    set storage bits index value fuel =
      some (.Err .BitOutOfRange, storage) := by
  have hstorage' : ¬ storage.size.toUInt32 <
      (if bits % 8 = 0 then bits / 8 else bits / 8 + 1) := by
    simpa [required] using hstorage
  simp [set, storage_bytes, hstorage', hindex]

/-- Counting an empty logical domain succeeds independently of backing bytes.
One fuel step is enough to evaluate the loop guard. -/
theorem count_zero (storage : Array UInt8) (fuel : Nat) :
    count_ones storage 0 (fuel + 1) = some (.Ok 0) := by
  simp [count_ones, storage_bytes, count_ones.loop1]

/-- Number of set bits in the low `width` positions of one byte. -/
def lowOnes (byte : UInt8) (width : Nat) : Nat :=
  ((List.range width).filter byte.toNat.testBit).length

/-- Count complete bytes by testing each logical bit independently. -/
def prefixOnes (storage : Array UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixOnes storage n + lowOnes (storage.getD n 0) 8

def logicalOnes (storage : Array UInt8) (bits : Nat) : Nat :=
  prefixOnes storage (bits / 8) + lowOnes (storage.getD (bits / 8) 0) (bits % 8)

private theorem lowOnes_le (b : UInt8) (n : Nat) : lowOnes b n ≤ n := by
  simpa [lowOnes] using List.length_filter_le b.toNat.testBit (List.range n)

theorem logicalOnes_le (storage : Array UInt8) (bits : Nat) : logicalOnes storage bits ≤ bits := by
  have hprefix (n : Nat) : prefixOnes storage n ≤ n * 8 := by
    induction n with
    | zero => simp [prefixOnes]
    | succ n ih =>
      have := lowOnes_le (storage.getD n 0) 8
      simp only [prefixOnes]
      omega
  unfold logicalOnes
  have := hprefix (bits / 8)
  have := lowOnes_le (storage.getD (bits / 8) 0) (bits % 8)
  omega

-- The finite lemma covers every byte, including each possible padding
-- pattern above the last logical bit. Checked by Lean's kernel.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem masked_bytes : ∀ b : Fin 256, ∀ n : Fin 9, 0 < n.val →
    bitset_popcount_byte (b.val.toUInt8 &&& ((255 : UInt8) >>> ((8 : UInt32) - n.val.toUInt32).toUInt8)) 0 =
      some (UInt32.ofNat (lowOnes b.val.toUInt8 n.val)) := by decide +kernel

private theorem masked_byte (b : UInt8) (n : UInt32) (fuel : Nat)
    (lo : 0 < n.toNat) (hi : n.toNat < 9) :
    bitset_popcount_byte (b &&& ((255 : UInt8) >>> ((8 : UInt32) - n).toUInt8)) fuel =
      some (UInt32.ofNat (lowOnes b n.toNat)) := by
  have h := masked_bytes ⟨b.toNat, b.toNat_lt⟩ ⟨n.toNat, hi⟩ lo
  simpa [Nat.toUInt8, Nat.toUInt32, UInt8.ofNat_toNat, UInt32.ofNat_toNat, bitset_popcount_byte] using h

private theorem whole_byte (b : UInt8) (fuel : Nat) :
    bitset_popcount_byte b fuel = some (UInt32.ofNat (lowOnes b 8)) := by
  have all : b &&& 255 = b := UInt8.and_neg_one
  simpa [all] using masked_byte b 8 fuel (by decide) (by decide)

private theorem count_loop (storage : Array UInt8) (whole i : UInt32) (fuel : Nat)
    (hi : i ≤ whole) (hf : whole.toNat - i.toNat < fuel) :
    count_ones.loop1 storage whole (UInt32.ofNat (prefixOnes storage i.toNat)) i fuel =
      some (UInt32.ofNat (prefixOnes storage whole.toNat), whole) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    by_cases heq : i = whole
    · simp [heq, count_ones.loop1]
    · have hlt := UInt32.lt_of_le_of_ne hi heq
      have hn := UInt32.lt_iff_toNat_lt.mp hlt
      have hnext : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        have := whole.toNat_lt
        exact Nat.mod_eq_of_lt (by omega)
      have hstep := ih (i + 1) (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
      simpa [count_ones.loop1, hlt, whole_byte, hnext, prefixOnes, UInt32.ofNat_add] using hstep

/-- With sufficient storage and loop fuel, the extracted count equals the
number of set bits in the logical domain. `logicalOnes_le` bounds the
natural result by the original UInt32 capacity, so the conversion is exact. -/
theorem count_exact (storage : Array UInt8) (bits : UInt32) (fuel : Nat)
    (hs : required bits ≤ storage.size.toUInt32) (hf : bits.toNat / 8 < fuel) :
    count_ones storage bits fuel = some (.Ok (UInt32.ofNat (logicalOnes storage bits.toNat))) := by
  have hsize := UInt32.not_lt.mpr hs
  have hw : (bits / 8).toNat = bits.toNat / 8 := UInt32.toNat_div bits 8
  have ht : (bits % 8).toNat = bits.toNat % 8 := UInt32.toNat_mod bits 8
  have loop := count_loop storage (bits / 8) 0 fuel (by simp) (by simpa [hw] using hf)
  change count_ones.loop1 storage (bits / 8) 0 0 fuel = _ at loop
  have sz : storage_bytes bits fuel = some (required bits) := by simp [storage_bytes, required]
  by_cases hz : bits % 8 = 0
  · have htz : bits.toNat % 8 = 0 := by rw [← ht, hz]; rfl
    simp [count_ones, sz, hsize, loop, hz, logicalOnes, hw, htz, lowOnes]
  · have hn : (bits % 8).toNat ≠ 0 := fun h => hz ((UInt32.toNat_inj (b := 0)).mp h)
    have mask := masked_byte (storage.getD (bits / 8).toNat 0) (bits % 8) fuel (by omega) (by omega)
    simp [hw, ht] at mask
    simp [count_ones, sz, hsize, loop, hz, mask, logicalOnes, hw, UInt32.ofNat_add]

end Oak.Stdlib.Bitset
