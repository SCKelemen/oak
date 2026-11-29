import Oak.Stdlib.Utf8VectorLaws
import Oak.Stdlib.Utf8RestartLaws

/-!
# The extracted UTF-8 validator over whole byte views

Relate the source offsets and scratch array to successive model blocks.
Each full-block guard is checked before subtracting in `UInt32`, and
the last block is assembled even for an empty or block-aligned view.
-/

namespace Oak.Stdlib.Utf8Vector

open Oak.Utf8Blocks Oak.Utf8Flat
open Oak.Simd (Bytes16)
open Oak.Stdlib.Utf8 (vectorBytes)

local notation "H1" => Bytes16.load table_high1 0
local notation "L1" => Bytes16.load table_low1 0
local notation "H2" => Bytes16.load table_high2 0

private theorem pack_any (v : V) : Bytes16.any (pack v) = vany v := by
  apply Bool.eq_iff_iff.mpr
  simp [Bytes16.any, pack, vany, Vector.any_eq_true, List.any_eq_true]
  simp only [← UInt8.toBitVec_inj, UInt8.toBitVec_zero]

private theorem load_block (src : Array UInt8) (off : UInt32) (b : Nat) (pos : off.toNat = 16*b) :
    Bytes16.load src off = pack (blockOf (vectorBytes src) b) := by
  ext i hi
  simp [Bytes16.load, pack, blockOf, pos, byteAt, vectorBytes, Array.getD, List.getD_eq_getElem?_getD]
  split <;> simp_all

private theorem add_offset (off : UInt32) (k : UInt32) (fits : off.toNat + k.toNat < 2 ^ 32) :
    (off + k).toNat = off.toNat + k.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt fits]

private theorem full_guard (n off width : UInt32) :
    (decide (n ≥ width) && decide (off ≤ n - width)) = decide (off.toNat + width.toNat ≤ n.toNat) := by
  by_cases h : width ≤ n
  · have hw := UInt32.le_iff_toNat_le.mp h
    simp [h, UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ h]
    omega
  · have short := h
    rw [UInt32.le_iff_toNat_le] at short
    simp [h, show ¬off.toNat + width.toNat ≤ n.toNat by omega]

private def packedState (s : St) (b : Nat) :=
  (pack s.error, pack s.prev, pack s.incomplete, (16 * b).toUInt32)

private theorem groups_run (src : Array UInt8) (sizeFits : src.size < 2 ^ 32)
    (g b fuel : Nat) (s : St) (off : UInt32) (pos : off.toNat = 16 * b)
    (span : 16 * b + 64 * g ≤ src.size) (end_ : src.size < 16 * b + 64 * (g+1))
    (enough : g < fuel) :
    valid.loop1 src H1 L1 H2 (pack maxima) (pack highBit) (pack zero)
        (pack s.error) (pack s.prev) (pack s.incomplete) off fuel =
      some (packedState (runSteps (vectorBytes src) s b g) (b + 4*g)) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction g generalizing b fuel s off with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [valid.loop1, full_guard, n, pos]
      simp only [show (64 : UInt32).toNat = 64 from rfl, decide_eq_false (show ¬16*b+64 ≤ src.size by omega),
        Bool.false_eq_true, if_false]
      simp [packedState, runSteps, ←pos]
  | succ g ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      let bs := vectorBytes src
      let a := blockOf bs b
      let c1 := blockOf bs (b+1)
      let c2 := blockOf bs (b+2)
      let c3 := blockOf bs (b+3)
      have aligned (blocks : Nat) (delta : UInt32) (bytes : delta.toNat = 16 * blocks)
          (inGroup : blocks ≤ 4) : (off + delta).toNat = 16 * (b + blocks) := by
        rw [add_offset off delta (by omega), pos, bytes]
        omega
      have d1 := aligned 1 16 rfl (by decide)
      have d2 := aligned 2 32 rfl (by decide)
      have d3 := aligned 3 48 rfl (by decide)
      have d4 := aligned 4 64 rfl (by decide)
      have rest := ih (b+4) fuel (step64 s a c1 c2 c3) (off+64) d4 (by omega) (by omega) (by omega)
      rw [show b+4*(g+1) = b+4+4*g by omega, runSteps]
      rw [valid.loop1, full_guard, n, pos]
      simp only [show (64 : UInt32).toNat = 64 from rfl, decide_eq_true (show 16*b+64 ≤ src.size by omega),
        if_true, load_block src _ b pos, load_block src _ (b+1) d1, load_block src _ (b+2) d2, load_block src _ (b+3) d3,
        pack_or, pack_and, pack_any]
      by_cases high : vany (vand (vor (vor a c1) (vor c2 c3)) highBit) = true <;>
        simp only [a, c1, c2, c3, bs] at high rest <;>
        simpa only [step64, high, Bool.false_eq_true, if_true, if_false, check_blocks_spec, bind, Option.bind, pure, Pure.pure,
          pack_or, pack_sub, incomplete] using rest

private theorem blocks_run (src : Array UInt8) (sizeFits : src.size < 2 ^ 32)
    (count b fuel : Nat) (s : St) (off : UInt32) (pos : off.toNat = 16 * b)
    (span : 16 * (b + count) ≤ src.size) (end_ : src.size < 16 * (b + count + 1))
    (enough : count < fuel) :
    valid.loop2 src H1 L1 H2 (pack maxima) (pack highBit) (pack zero)
        (pack s.error) (pack s.prev) (pack s.incomplete) off fuel =
      some (packedState (runBlocks (vectorBytes src) s b count) (b + count)) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction count generalizing b fuel s off with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [valid.loop2, full_guard, n, pos]
      simp only [show (16 : UInt32).toNat = 16 from rfl, decide_eq_false (show ¬16*b+16 ≤ src.size by omega),
        Bool.false_eq_true, if_false]
      simp [packedState, runBlocks, ←pos]
  | succ count ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      let input := blockOf (vectorBytes src) b
      have next : (off+16).toNat = 16*(b+1) := by
        rw [add_offset off 16 (by change off.toNat+16 < 2^32; omega)]
        change off.toNat+16 = 16*(b+1)
        omega
      have rest := ih (b+1) fuel (Oak.Utf8Blocks.step s input) (off+16) next (by omega) (by omega) (by omega)
      rw [show b+(count+1) = b+1+count by omega, runBlocks]
      rw [valid.loop2, full_guard, n, pos]
      simp only [show (16 : UInt32).toNat = 16 from rfl, decide_eq_true (show 16*b+16 ≤ src.size by omega),
        if_true, load_block src _ b pos, pack_and, pack_any]
      by_cases high : vany (vand input highBit) = true <;>
        simp only [input] at high rest <;>
        simpa only [Oak.Utf8Blocks.step, Bool.false_eq_true, stepAscii, stepChecked, high, if_true, if_false, check_block_spec, bind, Option.bind,
          pure, Pure.pure, pack_or, pack_sub, incomplete] using rest

/-- The first `copied` bytes have been copied to the scratch array. -/
private def tailImage (src : Array UInt8) (b copied : Nat) : Array UInt8 :=
  (Vector.ofFn (n := 16) fun j =>
    if j.val < copied then src.getD (16 * b + j.val) 0 else 0).toArray

private theorem tail_write (src : Array UInt8) (b i : Nat) :
    (tailImage src b i).setIfInBounds i (src.getD (16*b+i) 0) = tailImage src b (i+1) := by
  apply Array.ext
  · simp [tailImage]
  · intro j hj hj'
    have inRange : j < (tailImage src b i).size := by simpa [tailImage] using hj
    rw [Array.getElem_setIfInBounds inRange]
    simp only [tailImage, Vector.getElem_toArray, Vector.getElem_ofFn]
    by_cases e : i = j
    · subst j
      simp
    · by_cases h : j < i <;> simp [e, h, show (j < i+1) ↔ (j < i) by omega]

private theorem tail_run (src : Array UInt8) (sizeFits : src.size < 2 ^ 32)
    (b : Nat) (off i : UInt32) (fuel : Nat) (pos : off.toNat = 16*b)
    (bound : 16*b+i.toNat ≤ src.size)
    (enough : src.size-(16*b+i.toNat) < fuel) :
    valid.loop3 src src.size.toUInt32 off (tailImage src b i.toNat) i fuel =
      some (tailImage src b (src.size-16*b), (src.size-16*b).toUInt32) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    have sum_ := add_offset off i (by omega)
    rw [valid.loop3]
    by_cases more : 16*b+i.toNat < src.size
    · have next := add_offset i 1 (by change i.toNat + 1 < 2 ^ 32; omega)
      change (i+1).toNat = i.toNat+1 at next
      have guard : off + i < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      simp only [guard, decide_true, if_true, sum_, pos]
      rw [tail_write src b i.toNat, ← next]
      exact ih (i+1) (by omega) (by omega)
    · have guard : ¬off + i < src.size.toUInt32 := by rw [UInt32.lt_iff_toNat_lt]; omega
      have done_ : src.size-16*b = i.toNat := by omega
      simp [guard, done_]

private theorem tail_block (src : Array UInt8) (b : Nat) :
    Bytes16.load (tailImage src b (src.size-16*b)) 0 = pack (blockOf (vectorBytes src) b) := by
  ext j hj
  simp only [Bytes16.load, pack, blockOf, Vector.getElem_ofFn, UInt32.toNat_zero,
    Nat.zero_add, Oak.Stdlib.Utf8.vector_byte, UInt8.ofBitVec_toBitVec]
  have inTail : j < (tailImage src b (src.size-16*b)).size := by simpa [tailImage] using hj
  rw [Array.getD, dif_pos inTail, Array.getInternal_eq_getElem]
  simp only [tailImage, Vector.getElem_toArray, Vector.getElem_ofFn]
  by_cases live : j < src.size-16*b
  · simp [live]
  · simp [live, Array.getD, show ¬16*b+j < src.size by omega]

/-- The source validator returns the block program's Boolean for every byte view
whose length is representable in Oak. The fuel bound covers the longest of
the three independently fuelled loops. -/
theorem valid_program (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : max (src.size / 64) (max ((src.size / 16) % 4) (src.size % 16)) < fuel) :
    valid src fuel = some (!(vany (vor (program (vectorBytes src)).error
      (program (vectorBytes src)).incomplete))) := by
  let bs := vectorBytes src
  let g := src.size / 64
  let q := src.size / 16
  let first := runSteps bs init 0 g
  let st := runBlocks bs first (4*g) (q-4*g)
  have arithmetic : 4*g ≤ q ∧ 16*q ≤ src.size ∧ src.size < 16*(q+1) ∧
      q-4*g = q%4 ∧ src.size-16*q = src.size%16 := by dsimp [q, g]; omega
  have gFits := groups_run src sizeFits g 0 fuel init 0 rfl
    (by dsimp [g]; omega) (by dsimp [g]; omega) (by dsimp [g]; omega)
  have h1 : valid.loop1 src H1 L1 H2 (pack maxima) (pack highBit) (pack zero)
        (pack zero) (pack zero) (pack zero) 0 fuel = some (packedState first (4*g)) := by
    simpa [init, first, bs] using gFits
  have npos : (16*(4*g)).toUInt32.toNat = 16*(4*g) := Nat.mod_eq_of_lt (by omega)
  have h2 : valid.loop2 src H1 L1 H2 (pack maxima) (pack highBit) (pack zero)
      (pack first.error) (pack first.prev) (pack first.incomplete) (16*(4*g)).toUInt32 fuel =
      some (packedState st q) := by
    simpa only [st, bs, show 4*g+(q-4*g)=q by omega] using
      blocks_run src sizeFits (q-4*g) (4*g) fuel first _ npos (by omega) (by omega)
        (by change max g (max (q % 4) (src.size % 16)) < fuel at enough; omega)
  have tpos : (16*q).toUInt32.toNat = 16*q := Nat.mod_eq_of_lt (by omega)
  have ht := tail_run src sizeFits q (16*q).toUInt32 0 fuel tpos
    (by change 16*q+0 ≤ src.size; omega)
    (by change src.size - (16*q+0) < fuel; omega)
  have empty_ : tailImage src q 0 =
      #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by rfl
  change valid.loop3 src src.size.toUInt32 (16*q).toUInt32 (tailImage src q 0) 0 fuel = _ at ht
  rw [empty_] at ht
  have length_ : bs.length = src.size := by simp [bs, vectorBytes]
  have model : program (vectorBytes src) = Oak.Utf8Blocks.step st (blockOf bs q) := by
    change program bs = _
    simp only [program, length_]
    rfl
  have highConst : Bytes16.splat 128 = pack highBit := pack_splat _
  have zeroConst : Bytes16.splat 0 = pack zero := pack_splat _
  simp only [valid, model, incomplete_table_spec, highConst, zeroConst, h1, packedState,
    bind, Option.bind, h2, ht, tail_block, pack_and, pack_any]
  by_cases high : vany (vand (blockOf bs q) highBit) = true <;>
    simp only [bs] at high ⊢ <;>
    simp [Oak.Utf8Blocks.step, high, stepAscii, stepChecked, check_block_spec, pack_or,
      pack_sub, pack_any, incomplete]

/-- Extracted `utf8.valid` accepts precisely Unicode Table 3-7. -/
theorem valid_iff_unicode (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : max (src.size / 64) (max ((src.size / 16) % 4) (src.size % 16)) < fuel) :
    valid src fuel = some true ↔ Oak.Utf8Validity.Valid (src.toList.map UInt8.toNat) := by
  rw [valid_program src fuel sizeFits enough]
  simpa [verdict, vectorBytes, List.map_map, Function.comp_def]
    using program_valid (vectorBytes src)

end Oak.Stdlib.Utf8Vector
