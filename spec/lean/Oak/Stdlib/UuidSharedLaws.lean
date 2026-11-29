import Std.Tactic.BVDecide
import Oak.Stdlib.UuidSharedExtracted
import Oak.Stdlib.UuidLaws

/-!
# Oak.Stdlib.UuidSharedLaws — the word arithmetic of the shared generator

`Oak/Stdlib/UuidSharedExtracted.lean` is the extraction of the pure part of
`stdlib/uuidshared.oak`: the packing of a timestamp and a counter into one
word, the successor of a word at a clock reading, and the UUID a word is
stored as. The entry point `uuidshared_v7` is a compare-exchange loop over
an atomic cell, which the extraction does not cover.

Proved here, for every word and every clock reading:

* `pack_millis`, `pack_counter`, `pack_unpack`: the packing round-trips;
* `next_gt`: the successor is strictly greater than the word, unless the
  word is exhausted (`exhausted_iff`: the largest word, with a clock that is
  not past it);
* `next_millis_ge`, `next_not_behind`: the timestamp never decreases and is
  never behind the clock reading, so a clock that goes backward changes
  nothing but the counter (`next_stale`), and a clock that advances is
  adopted with counter zero (`next_fresh`);
* `value_eq`, `value_stamped`, `value_millis`: the UUID of a word is a
  version 7 value with the RFC variant whose timestamp is the word's;
* `value_compare`, `value_injective`: the order of words is the bytewise
  order of their UUIDs (`uuid_compare`) and distinct words give distinct
  UUIDs, whatever the random bits.

Not proved: anything about threads. That the values returned by concurrent
calls are distinct and increasing in the order of the successful
compare-exchanges is model-checked (`spec/tla/uuid`) and stress-tested
(`compiler/e2e_stdlib_uuidshared_test.go`). Those arguments rest on
`next_gt`: every successful compare-exchange replaces the word by a
strictly greater one.
-/

namespace Oak.Stdlib.UuidShared

set_option maxRecDepth 65536

open Oak.Stdlib.Uuid (words overwrite16 versioned varianted)

/-! ## The word -/

/-- `uuidshared_pack`. -/
def pack (millis counter : UInt64) : UInt64 := (millis <<< (16 : UInt64)) ||| (counter &&& (65535 : UInt64))

/-- `uuidshared_next`. -/
def next (word now : UInt64) : UInt64 := if (now <<< (16 : UInt64)) > word then now <<< (16 : UInt64) else word + 1

/-- `uuidshared_exhausted`. -/
def exhausted (word now : UInt64) : Bool := decide ((now <<< (16 : UInt64)) ≤ word) && (word == (18446744073709551615 : UInt64))

theorem pack_eq (millis counter : UInt64) (fuel : Nat) : uuidshared_pack millis counter fuel = some (pack millis counter) := rfl

theorem millis_eq (word : UInt64) (fuel : Nat) : uuidshared_millis word fuel = some (word >>> (16 : UInt64)) := rfl

theorem counter_eq (word : UInt64) (fuel : Nat) : uuidshared_counter word fuel = some (word &&& (65535 : UInt64)) := rfl

theorem next_eq (word now : UInt64) (fuel : Nat) : uuidshared_next word now fuel = some (next word now) := by
  simp [uuidshared_next, next]

theorem exhausted_eq (word now : UInt64) (fuel : Nat) : uuidshared_exhausted word now fuel = some (exhausted word now) := rfl

theorem pack_millis (millis counter : UInt64) (hm : millis ≤ 281474976710655) : pack millis counter >>> (16 : UInt64) = millis := by
  unfold pack; bv_decide (config := { timeout := 120 })

theorem pack_counter (millis counter : UInt64) (hc : counter ≤ 65535) : pack millis counter &&& (65535 : UInt64) = counter := by
  unfold pack; bv_decide (config := { timeout := 120 })

theorem pack_unpack (word : UInt64) : pack (word >>> (16 : UInt64)) (word &&& (65535 : UInt64)) = word := by
  unfold pack; bv_decide (config := { timeout := 120 })

/-- The only word without a successor is the largest, at a clock that is
not past it. -/
theorem exhausted_iff (word now : UInt64) (hn : now ≤ 281474976710655) :
    exhausted word now = true ↔ word = 18446744073709551615 := by
  unfold exhausted; bv_decide (config := { timeout := 120 })

/-- The successor is strictly greater: every successful compare-exchange
moves the generator forward, whatever the clock reading. -/
theorem next_gt (word now : UInt64) (hx : exhausted word now = false) : word < next word now := by
  unfold exhausted at hx; unfold next; bv_decide (config := { timeout := 120 })

/-- The timestamp never decreases. -/
theorem next_millis_ge (word now : UInt64) (hx : exhausted word now = false) :
    word >>> (16 : UInt64) ≤ next word now >>> (16 : UInt64) := by
  unfold exhausted at hx; unfold next; bv_decide (config := { timeout := 120 })

/-- The timestamp is never behind the clock reading. -/
theorem next_not_behind (word now : UInt64) (hn : now ≤ 281474976710655) (hx : exhausted word now = false) :
    now ≤ next word now >>> (16 : UInt64) := by
  unfold exhausted at hx; unfold next; bv_decide (config := { timeout := 120 })

/-- A clock past the word's timestamp is adopted with counter zero. -/
theorem next_fresh (word now : UInt64) (hn : now ≤ 281474976710655) (h : word >>> (16 : UInt64) < now) :
    next word now = pack now 0 := by
  unfold next pack; bv_decide (config := { timeout := 120 })

/-- A clock at or before the word's timestamp, stalled or set back, counts:
the successor is the word plus one. -/
theorem next_stale (word now : UInt64) (hn : now ≤ 281474976710655) (h : now ≤ word >>> (16 : UInt64)) :
    next word now = word + 1 := by
  unfold next; bv_decide (config := { timeout := 120 })

/-! ## The value of a word -/

/-- The high word of the UUID of `word`: timestamp, version 7, the counter's
high twelve bits. -/
def high (word : UInt64) : UInt64 :=
  (((word >>> (16 : UInt64)) <<< (16 : UInt64)) ||| (28672 : UInt64)) ||| ((word &&& (65535 : UInt64)) >>> (4 : UInt64))

/-- The low word: the variant, the counter's low four bits, 58 random bits. -/
def low (word rand : UInt64) : UInt64 :=
  ((9223372036854775808 : UInt64) ||| ((word &&& (15 : UInt64)) <<< (58 : UInt64))) ||| (rand &&& (288230376151711743 : UInt64))

theorem put_words_eq (dst : Array UInt8) (hi lo : UInt64) (fuel : Nat) (hd : dst.size = 16) :
    uuid_put_words dst hi lo fuel = some ((), words hi lo) := by
  have hfits : decide (dst.size.toUInt32 ≥ (16 : UInt32)) = true := by rw [hd]; decide
  unfold uuid_put_words
  simp [hfits, overwrite16 dst hd, words]

/-- The UUID of a word: the two big-endian words `high` and `low`. -/
theorem value_eq (word rand : UInt64) (dst : Array UInt8) (f : Nat) (hd : dst.size = 16) :
    uuidshared_value word rand dst (f + 9) = some (.Ok 16, words (high word) (low word rand)) := by
  have hrange : ¬ ((281474976710655 : UInt64) < word >>> 16) := by bv_decide (config := { timeout := 120 })
  unfold uuidshared_value uuidshared_tail uuid_v7_from_bytes
  simp [hd, hrange, counter_eq, millis_eq, uuid_get_be, uuid_get_be.loop1, uuid_version_bits, uuid_variant_bits,
    put_words_eq _ _ _ _ hd, UUID_SIZE, UUID_V7_MILLIS_MAX, Array.setIfInBounds, Array.set]
  congr 1
  · unfold high; bv_decide (config := { timeout := 120 })
  · unfold low; bv_decide (config := { timeout := 120 })

theorem high_versioned (word : UInt64) : high word = versioned (high word) 7 := by
  unfold high versioned; bv_decide (config := { timeout := 120 })

theorem low_varianted (word rand : UInt64) : low word rand = varianted (low word rand) := by
  unfold low varianted; bv_decide (config := { timeout := 120 })

theorem high_version (word : UInt64) : ((high word >>> 8).toUInt8 >>> 4) = 7 := by
  unfold high; bv_decide (config := { timeout := 120 })

theorem high_millis (word : UInt64) : high word >>> 16 = word >>> 16 := by
  unfold high; bv_decide (config := { timeout := 120 })

/-- The UUID of a word reports version 7 and the RFC variant to the `uuid`
package's readers. -/
theorem value_stamped (word rand : UInt64) : Oak.Stdlib.Uuid.Stamped 7 (words (high word) (low word rand)) := by
  rw [high_versioned, low_varianted]
  exact Oak.Stdlib.Uuid.stamped_words _ _ 7 (by decide)

/-- Its timestamp, as `uuid_v7_millis` reads it, is the word's. -/
theorem value_millis (word rand : UInt64) (f : Nat) :
    Oak.Stdlib.Uuid.uuid_v7_millis (words (high word) (low word rand)) (f + 7) = some (.Some (word >>> (16 : UInt64))) := by
  rw [Oak.Stdlib.Uuid.millis_words _ _ f (high_version word), high_millis]

/-- The order of words is the bytewise order of their UUIDs, whatever the
random bits: a greater word is a greater value under `uuid_compare`. -/
theorem value_compare (w1 w2 r1 r2 : UInt64) (f : Nat) (h : w1 < w2) :
    Oak.Stdlib.Uuid.uuid_compare (words (high w1) (low w1 r1)) (words (high w2) (low w2 r2)) (f + 17) = some (-1) := by
  apply Oak.Stdlib.Uuid.compare_words
  unfold high low
  bv_decide (config := { timeout := 120 })

/-- Distinct words are distinct values, whatever the random bits. -/
theorem value_injective (w1 w2 r1 r2 : UInt64) (h : words (high w1) (low w1 r1) = words (high w2) (low w2 r2)) : w1 = w2 := by
  have hh : high w1 = high w2 ∧ (low w1 r1 >>> 58) = (low w2 r2 >>> 58) := by
    simp only [words, Array.mk.injEq, List.cons.injEq] at h
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, _⟩ := h
    constructor <;> bv_decide (config := { timeout := 120 })
  obtain ⟨h1, h2⟩ := hh
  unfold high at h1
  unfold low at h2
  bv_decide (config := { timeout := 120 })

end Oak.Stdlib.UuidShared
