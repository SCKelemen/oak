import Oak.Stdlib.Utf8VectorExtracted
import Oak.Utf8Blocks

/-!
# The extracted vector classifier and the block model

Packing a model block selects its sixteen live lanes. The correspondence
uses the actual three lookup tables and saturating-subtraction thresholds
from the package extraction.
-/

namespace Oak.Stdlib.Utf8Vector

open Oak.Utf8Blocks Oak.Utf8Stream
open Oak.Simd (Bytes16)

def pack (v : V) : Bytes16 := Vector.ofFn fun i => UInt8.ofBitVec (v i.val)

theorem pack_and (a b : V) : Bytes16.andMask (pack a) (pack b) = pack (vand a b) := by
  ext i hi
  simp [Bytes16.andMask, pack, vand]

theorem pack_or (a b : V) : Bytes16.orMask (pack a) (pack b) = pack (vor a b) := by
  ext i hi
  simp [Bytes16.orMask, pack, vor]

private theorem pack_xor (a b : V) : Bytes16.xorMask (pack a) (pack b) = pack (vxor a b) := by
  ext i hi
  simp [Bytes16.xorMask, pack, vxor]

theorem pack_sub (a b : V) : Bytes16.subSat (pack a) (pack b) = pack (vsubs a b) := by
  ext i hi
  simp [Bytes16.subSat, pack, vsubs, satSub]
  split <;> split <;> first | rfl | contradiction

theorem pack_splat (x : UInt8) : Bytes16.splat x = pack (vsplat x.toBitVec) := by
  ext i hi
  simp [Bytes16.splat, pack, vsplat]

private theorem pack_shr_four (a : V) : Bytes16.shr (pack a) 4 = some (pack (vshr 4 a)) := by
  simp [Bytes16.shr]
  ext i hi
  simp [pack, vshr]

private theorem pack_prev (p v : V) (n : UInt32) (hn : n ≤ 16) :
    Bytes16.prev (pack p) (pack v) n = some (pack (vprev n.toNat p v)) := by
  simp only [Bytes16.prev, if_pos hn, Option.some.injEq]
  ext i hi
  simp only [pack, Vector.getElem_ofFn, vprev]
  split
  · have size : n.toNat ≤ 16 := UInt32.le_iff_toNat_le.mp hn
    simp [Array.getD, show 16 - n.toNat + i < 16 by omega]
  · simp [Array.getD, show i - n.toNat < 16 by omega]

local notation "H1" => Bytes16.load table_high1 0
local notation "L1" => Bytes16.load table_low1 0
local notation "H2" => Bytes16.load table_high2 0

private theorem table_entries (i : Fin 256) :
    ((H1).toArray.getD i.val 0).toBitVec = high1Tbl (BitVec.ofNat 8 i.val) ∧
    ((L1).toArray.getD i.val 0).toBitVec = low1Tbl (BitVec.ofNat 8 i.val) ∧
    ((H2).toArray.getD i.val 0).toBitVec = high2Tbl (BitVec.ofNat 8 i.val) := by
  revert i
  decide +kernel

private theorem pack_lookup (table : Bytes16) (model : BitVec 8 → BitVec 8)
    (entries : ∀ i : Fin 256, (table.toArray.getD i.val 0).toBitVec = model (BitVec.ofNat 8 i.val))
    (idx : V) : Bytes16.tbl table (pack idx) = pack (vtbl model idx) := by
  ext i hi
  apply UInt8.toBitVec_inj.mp
  simpa [Bytes16.tbl, pack, vtbl] using entries ⟨(idx i).toNat, (idx i).isLt⟩

theorem special_cases_spec (input prev1 : V) (fuel : Nat) :
    special_cases H1 L1 H2 (pack input) (pack prev1) fuel = some (pack (specialCasesV input prev1)) := by
  simp only [special_cases, pack_shr_four, bind, Option.bind, pure, Pure.pure,
    pack_splat, pack_and, pack_lookup H1 high1Tbl (fun i => (table_entries i).1),
    pack_lookup L1 low1Tbl (fun i => (table_entries i).2.1), pack_lookup H2 high2Tbl (fun i => (table_entries i).2.2)]
  rfl

theorem check_block_spec (prev input : V) (fuel : Nat) :
    check_block H1 L1 H2 (pack prev) (pack input) fuel = some (pack (checkBlock prev input)) := by
  simp only [check_block, pack_prev prev input 1 (by decide), pack_prev prev input 2 (by decide),
    pack_prev prev input 3 (by decide), bind, Option.bind, special_cases_spec, pack_splat,
    pack_sub, pack_or, pack_and, pack_xor]
  rfl

theorem check_blocks_spec (prev a b c d : V) (fuel : Nat) :
    check_blocks H1 L1 H2 (pack prev) (pack a) (pack b) (pack c) (pack d) fuel =
      some (pack (checkBlocks prev a b c d)) := by
  simp only [check_blocks, check_block_spec, bind, Option.bind, pack_or]
  rfl

theorem incomplete_table_spec : Bytes16.load incomplete_max 0 = pack maxima := by
  decide +kernel

end Oak.Stdlib.Utf8Vector
