import Oak.Stdlib.UuidSimdExtracted
import Oak.Stdlib.UuidLaws

/-!
# Oak.Stdlib.UuidSimdLaws — the vector formatter's kernel is the scalar text

`stdlib/uuidsimd.oak` formats a sixteen-byte value with three calls of its
vector kernel `chunk`, storing the results at text offsets 0, 16 and 20.
`Oak/Stdlib/UuidSimdExtracted.lean` is the extraction of `chunk`, of the
package's lookup tables, and of three drivers (`drive_chunk_a`, `_b`, `_c`,
written in `compiler/lean_stdlib_extract_test.go`) that make exactly the
three calls of the loop body with those tables. The vector operations are
the lane-wise model of `Oak/Simd.lean` (`docs/spec/93-simd.md`).

Proved, for every sixteen-byte value and either case:

* `chunk_eq`: what the extracted `chunk` computes in each lane, for any
  tables;
* `drive_chunk_a_eq`, `drive_chunk_b_eq`, `drive_chunk_c_eq`: the three
  vectors are characters 0..15, 16..31 and 20..35 of `textOf upper x`, the
  text `uuid.uuid_format` writes (`Oak.Stdlib.Uuid.uuid_format_eq`);
* `chunks_cover`: those three ranges, stored at offsets 0, 16 and 20, are
  the whole thirty-six characters (the second and third overlap on 20..31
  and agree there);
* `kernel_is_scalar`: together, the three vectors are byte for byte what
  the extracted `uuid_format` writes.

NOT proved: `uuidsimd_format` itself. Its loop writes through
`simd.store_u8x16`, which is outside the extracted subset, so the function
is not extracted; that it loads each value, makes these three calls and
stores them at `o`, `o + 16`, `o + 20` for every value in the buffer, and
its length checks, are read off the source and covered by the differential
test (`TestE2EStdlibUuidSimdFormatMatchesScalar`) and the property test.
The drivers are test-harness code restating the loop body's three calls;
they are type-checked and extracted, but they are not the loop.
https://datatracker.ietf.org/doc/html/rfc9562#section-4
-/

namespace Oak.Stdlib.UuidSimd

open Oak.Stdlib.Uuid (textOf)
open Oak.Simd

set_option maxRecDepth 65536

/-- Lane `j` of `chunk` as a function of the tables' lane and the source
byte the lane spreads. -/
def lane (digits : Array UInt8) (high low outside hyphen : UInt8) (b : UInt8) : UInt8 :=
  digits.getD ((((b >>> 4) &&& high) ||| (b &&& low)) ||| outside).toNat 0 ||| hyphen

/-- The extracted `chunk`, lane by lane, for any operands. -/
theorem chunk_eq (value digits source high low outside hyphen : Bytes16) (fuel : Nat) :
    chunk value digits source high low outside hyphen fuel =
      some (Vector.ofFn fun j : Fin 16 =>
        lane digits.toArray high[j] low[j] outside[j] hyphen[j] (value.toArray.getD source[j].toNat 0)) := by
  have hshr : ∀ v : Bytes16, Bytes16.shr v (4 : UInt32) = some (Vector.map (fun (x : UInt8) => x >>> (4 : UInt8)) v) := by
    intro v
    unfold Bytes16.shr
    rw [if_pos (by decide)]
    rfl
  unfold chunk
  simp only [hshr, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
  apply Vector.ext
  intro j hj
  simp [Bytes16.tbl, Bytes16.orMask, Bytes16.andMask, lane]

theorem load_get (table : Array UInt8) (j : Nat) (h : j < 16) : (Bytes16.load table 0)[j] = table.getD j 0 := by
  simp [Bytes16.load]

theorem load_toArray_getD (table : Array UInt8) (j : Nat) (h : j < 16) :
    (Bytes16.load table 0).toArray.getD j 0 = table.getD j 0 := by
  simp [Bytes16.load, h]

/-- The digit vector `uuidsimd_format` loads. -/
def digitsVec (upper : Bool) : Bytes16 := if upper then Bytes16.load HEX_UPPER 0 else Bytes16.load HEX_LOWER 0

theorem drive_digits_eq (upper : Bool) (fuel : Nat) : drive_digits upper fuel = some (digitsVec upper) := by
  simp [drive_digits, digitsVec]

/-- A chunk with the package's tables, lane by lane. -/
theorem drive_eq (value : Bytes16) (upper : Bool) (S H L O Y : Array UInt8) (fuel : Nat) :
    chunk value (digitsVec upper) (Bytes16.load S 0) (Bytes16.load H 0) (Bytes16.load L 0)
        (Bytes16.load O 0) (Bytes16.load Y 0) fuel =
      some (Vector.ofFn fun j : Fin 16 =>
        lane (digitsVec upper).toArray (H.getD j.val 0) (L.getD j.val 0) (O.getD j.val 0) (Y.getD j.val 0)
          (value.toArray.getD (S.getD j.val 0).toNat 0)) := by
  rw [chunk_eq]
  refine congrArg some (Vector.ext ?_)
  intro j hj
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, load_get _ j hj]

/-- Sixteen characters of the text of `x` from offset `off`, as a vector. -/
def textAt (upper : Bool) (x : Array UInt8) (off : Nat) : Bytes16 :=
  Vector.ofFn fun j : Fin 16 => (textOf upper x).getD (off + j.val) 0

theorem cases16 (P : Fin 16 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) (h8 : P ⟨8, by decide⟩) (h9 : P ⟨9, by decide⟩) (h10 : P ⟨10, by decide⟩) (h11 : P ⟨11, by decide⟩) (h12 : P ⟨12, by decide⟩) (h13 : P ⟨13, by decide⟩) (h14 : P ⟨14, by decide⟩) (h15 : P ⟨15, by decide⟩) : ∀ j, P j := by
  intro ⟨j, hj⟩
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨
      j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! A lane is one of three kinds, by its table entries: the high digit of
its source byte, the low digit, or a hyphen. Each is decided over every
byte in the kernel. -/

theorem lane_hi_fin : ∀ (u : Bool) (b : Fin 256),
    lane (digitsVec u).toArray 255 0 0 0 b.val.toUInt8 = Oak.Stdlib.Uuid.symbol u (b.val.toUInt8 >>> 4) := by
  decide +kernel

theorem lane_lo_fin : ∀ (u : Bool) (b : Fin 256),
    lane (digitsVec u).toArray 0 15 0 0 b.val.toUInt8 = Oak.Stdlib.Uuid.symbol u (b.val.toUInt8 &&& 15) := by
  decide +kernel

/-- A high-digit lane: the mask keeps the shifted nibble. -/
theorem lane_hi (u : Bool) (b : UInt8) : lane (digitsVec u).toArray 255 0 0 0 b = Oak.Stdlib.Uuid.symbol u (b >>> 4) := by
  have := lane_hi_fin u ⟨b.toNat, UInt8.toNat_lt b⟩
  simpa using this

/-- A low-digit lane: the mask keeps the low nibble. -/
theorem lane_lo (u : Bool) (b : UInt8) : lane (digitsVec u).toArray 0 15 0 0 b = Oak.Stdlib.Uuid.symbol u (b &&& 15) := by
  have := lane_lo_fin u ⟨b.toNat, UInt8.toNat_lt b⟩
  simpa using this

/-- A hyphen lane: its source index 255 reads zero, the marker 128 puts the
digit lookup out of range, and the hyphen is or-ed in. -/
theorem lane_hy (u : Bool) : lane (digitsVec u).toArray 0 0 128 45 0 = 45 := by
  cases u <;> decide

/-- Chunk A of the loop body is characters 0..15 of the scalar text,
for every value and either case. -/
theorem drive_chunk_a_eq (value : Bytes16) (upper : Bool) (fuel : Nat) :
    drive_chunk_a value upper fuel = some (textAt upper value.toArray 0) := by
  unfold drive_chunk_a
  simp only [drive_digits_eq, Option.bind_eq_bind, Option.bind_some, drive_eq, textAt]
  obtain ⟨⟨l⟩, hl⟩ := value
  match l, hl with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: [], _ =>
    refine congrArg some (congrArg Vector.ofFn (funext ?_))
    apply cases16 <;>
      simp [SOURCE_A, HIGH_A, LOW_A, OUTSIDE_A, HYPHEN_A, textOf, lane_hi, lane_lo, lane_hy]

/-- Chunk B of the loop body is characters 16..31 of the scalar text,
for every value and either case. -/
theorem drive_chunk_b_eq (value : Bytes16) (upper : Bool) (fuel : Nat) :
    drive_chunk_b value upper fuel = some (textAt upper value.toArray 16) := by
  unfold drive_chunk_b
  simp only [drive_digits_eq, Option.bind_eq_bind, Option.bind_some, drive_eq, textAt]
  obtain ⟨⟨l⟩, hl⟩ := value
  match l, hl with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: [], _ =>
    refine congrArg some (congrArg Vector.ofFn (funext ?_))
    apply cases16 <;>
      simp [SOURCE_B, HIGH_B, LOW_B, OUTSIDE_B, HYPHEN_B, textOf, lane_hi, lane_lo, lane_hy]

/-- Chunk C of the loop body is characters 20..35 of the scalar text,
for every value and either case. -/
theorem drive_chunk_c_eq (value : Bytes16) (upper : Bool) (fuel : Nat) :
    drive_chunk_c value upper fuel = some (textAt upper value.toArray 20) := by
  unfold drive_chunk_c
  simp only [drive_digits_eq, Option.bind_eq_bind, Option.bind_some, drive_eq, textAt]
  obtain ⟨⟨l⟩, hl⟩ := value
  match l, hl with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: [], _ =>
    refine congrArg some (congrArg Vector.ofFn (funext ?_))
    apply cases16 <;>
      simp [SOURCE_C, HIGH_C, LOW_C, OUTSIDE_C, HYPHEN_C, textOf, lane_hi, lane_lo, lane_hy]

/-- The three vectors, stored in order at offsets 0, 16 and 20 of a
thirty-six character window, are the whole scalar text: position `i` holds
lane `i - 20` of chunk C from 20 on, lane `i - 16` of chunk B on 16..19, and
lane `i` of chunk A below 16. (Chunks B and C overlap on 20..31, where they
agree; this is the store pattern of the loop body, which is not extracted.) -/
theorem chunks_cover (upper : Bool) (x : Array UInt8) (i : Nat) (hi : i < 36) :
    (textOf upper x).getD i 0 =
      if h : 20 ≤ i then (textAt upper x 20)[i - 20]'(by omega)
      else if h' : 16 ≤ i then (textAt upper x 16)[i - 16]'(by omega)
      else (textAt upper x 0)[i]'(by omega) := by
  by_cases h : 20 ≤ i
  · rw [dif_pos h]
    simp only [textAt, Vector.getElem_ofFn]
    rw [show 20 + (i - 20) = i by omega]
  · rw [dif_neg h]
    by_cases h' : 16 ≤ i
    · rw [dif_pos h']
      simp only [textAt, Vector.getElem_ofFn]
      rw [show 16 + (i - 16) = i by omega]
    · rw [dif_neg h']
      simp only [textAt, Vector.getElem_ofFn, Nat.zero_add]

/-- The kernel is the scalar formatter: for every sixteen-byte value and
either case, the three vectors the loop body computes, stored at offsets
0, 16 and 20, are byte for byte the thirty-six characters
`uuid.uuid_format` writes for that value. -/
theorem kernel_is_scalar (value : Bytes16) (upper : Bool) (txt : Array UInt8) (ht : txt.size = 36) (fuel : Nat) :
    ∃ (a b c : Bytes16) (out : Array UInt8),
      drive_chunk_a value upper fuel = some a ∧ drive_chunk_b value upper fuel = some b ∧
      drive_chunk_c value upper fuel = some c ∧
      Oak.Stdlib.Uuid.uuid_format txt value.toArray upper fuel = some (.Ok 36, out) ∧
      ∀ (i : Nat) (hi : i < 36), out.getD i 0 =
        if h : 20 ≤ i then c[i - 20]'(by omega) else if h' : 16 ≤ i then b[i - 16]'(by omega) else a[i]'(by omega) :=
  ⟨_, _, _, _, drive_chunk_a_eq value upper fuel, drive_chunk_b_eq value upper fuel, drive_chunk_c_eq value upper fuel,
    Oak.Stdlib.Uuid.uuid_format_eq value.toArray txt upper fuel value.size_toArray ht,
    fun i hi => chunks_cover upper value.toArray i hi⟩

end Oak.Stdlib.UuidSimd
