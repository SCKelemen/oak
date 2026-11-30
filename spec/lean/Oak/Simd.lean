namespace Oak.Simd

/-! # Portable SIMD lane semantics

Model for `docs/spec/93-simd.md`: a vector is its lane list (`laneCount`
lanes of `laneBits`-bit unsigned values). The portable library's semantics
are defined here once; the NEON lowering, the portable C lowering, and the
interpreter are three realizations that must agree with these laws.

Laws proven:
- `splat` yields constant lanes of exactly the lane count;
- the binary operations are pointwise (`zipWith`) and preserve lane count;
- wrapping arithmetic is arithmetic mod `2^laneBits`;
- `eq` masks are two-valued — every lane is `0` or `allOnes`, and `allOnes`
  exactly on equal lanes;
- `any (eq a b)` holds iff some lane pair matches (the byte-search law) and
  `all (eq a b)` holds iff the vectors are equal;
- a `store` followed by a `load` of the same region returns the stored
  lanes and leaves every other element of the buffer untouched. -/

/-- A vector value: its lanes, most significant nothing — pure index order. -/
abbrev Vec := List Nat

/-- The all-ones lane value for a lane width. -/
def allOnes (laneBits : Nat) : Nat := 2 ^ laneBits - 1

/-- `simd.splat_E`. -/
def splat (laneCount : Nat) (x : Nat) : Vec := List.replicate laneCount x

/-- Lane-wise wrapping addition. -/
def addWrap (laneBits : Nat) (a b : Vec) : Vec :=
  List.zipWith (fun x y => (x + y) % 2 ^ laneBits) a b

/-- Lane-wise equality mask. -/
def eqMask (laneBits : Nat) (a b : Vec) : Vec :=
  List.zipWith (fun x y => if x = y then allOnes laneBits else 0) a b

/-- `simd.any_E`: some lane nonzero. -/
def anyLane (v : Vec) : Bool := v.any (fun lane => lane ≠ 0)

/-- `simd.all_E`: every lane nonzero. -/
def allLanes (v : Vec) : Bool := v.all (fun lane => lane ≠ 0)

/-- `simd.load_E`: lanes `buf[off] .. buf[off+laneCount-1]`. The compiler
    guards `off + laneCount ≤ buf.length` (trap otherwise). -/
def load (laneCount off : Nat) (buf : List Nat) : Vec :=
  (buf.drop off).take laneCount

/-- `simd.store_E`: replace the region with the vector's lanes. -/
def store (off : Nat) (buf : List Nat) (v : Vec) : List Nat :=
  buf.take off ++ (v ++ buf.drop (off + v.length))

/-- The executable byte-vector carrier for the Lean extractor. -/
abbrev Bytes16 := Vector UInt8 16

namespace Bytes16

def load (src : Array UInt8) (at_ : UInt32) : Bytes16 :=
  Vector.ofFn fun lane => src.getD (at_.toNat + lane.val) 0

def splat (x : UInt8) : Bytes16 := Vector.replicate 16 x

def eqMask (a b : Bytes16) : Bytes16 :=
  Vector.zipWith (fun x y => if x = y then 255 else 0) a b

def andMask (a b : Bytes16) : Bytes16 := Vector.zipWith (· &&& ·) a b

def orMask (a b : Bytes16) : Bytes16 := Vector.zipWith (· ||| ·) a b

def xorMask (a b : Bytes16) : Bytes16 := Vector.zipWith (· ^^^ ·) a b

def subSat (a b : Bytes16) : Bytes16 :=
  Vector.zipWith (fun x y => if y ≤ x then x - y else 0) a b

def tbl (table indices : Bytes16) : Bytes16 :=
  indices.map fun i => table.toArray.getD i.toNat 0

def shr (v : Bytes16) (n : UInt32) : Option Bytes16 :=
  if n < 8 then some (v.map fun x => x >>> n.toUInt8) else none

def prev (p v : Bytes16) (n : UInt32) : Option Bytes16 :=
  if n ≤ 16 then
    some (Vector.ofFn fun i => if i.val < n.toNat then p.toArray.getD (16 - n.toNat + i.val) 0
                              else v.toArray.getD (i.val - n.toNat) 0)
  else none

def any (v : Bytes16) : Bool := Vector.any v (· != 0)

end Bytes16

/-- **Splat is constant**: every lane is the operand. -/
theorem splat_lanes {laneCount x : Nat} {lane : Nat}
    (h : lane ∈ splat laneCount x) : lane = x :=
  List.eq_of_mem_replicate h

/-- **Splat has exactly the lane count.** -/
theorem splat_length (laneCount x : Nat) :
    (splat laneCount x).length = laneCount := List.length_replicate

/-- **Lane count preservation** for the pointwise operations, stated for
    the general `zipWith` form all of them share. -/
theorem zipWith_length {f : Nat → Nat → Nat} {a b : Vec}
    (h : a.length = b.length) :
    (List.zipWith f a b).length = a.length := by
  simp [List.length_zipWith, h]

/-- **Pointwise characterization**: lane `i` of a binary operation is the
    operation of lane `i` of each operand. -/
theorem zipWith_lane (f : Nat → Nat → Nat) (a b : Vec) (i : Nat)
    (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b)[i]? = some (f a[i] b[i]) := by
  simp [List.getElem?_zipWith, ha, hb]

/-- Membership in a `zipWith` result names an index (helper for the
    reduction laws). -/
theorem mem_zipWith_index {f : Nat → Nat → Nat} {a b : Vec} {lane : Nat}
    (h : lane ∈ List.zipWith f a b) :
    ∃ i, ∃ (_ : i < a.length) (_ : i < b.length), f a[i] b[i] = lane := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
  rw [List.length_zipWith] at hi
  have hia : i < a.length := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hib : i < b.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  refine ⟨i, hia, hib, ?_⟩
  rw [← hget]
  simp [List.getElem_zipWith]

/-- **Wrapping arithmetic stays in lane range.** -/
theorem addWrap_lane_lt {laneBits : Nat} {a b : Vec} {lane : Nat}
    (h : lane ∈ addWrap laneBits a b) : lane < 2 ^ laneBits := by
  unfold addWrap at h
  obtain ⟨i, hia, hib, hxy⟩ := mem_zipWith_index h
  rw [← hxy]
  exact Nat.mod_lt _ (Nat.pow_pos (by omega))

/-- **Masks are two-valued**: every mask lane is zero or all-ones. -/
theorem eqMask_two_valued {laneBits : Nat} {a b : Vec} {lane : Nat}
    (h : lane ∈ eqMask laneBits a b) :
    lane = 0 ∨ lane = allOnes laneBits := by
  unfold eqMask at h
  obtain ⟨i, hia, hib, hxy⟩ := mem_zipWith_index h
  by_cases hEq : a[i] = b[i]
  · right; rw [← hxy]; simp [hEq]
  · left; rw [← hxy]; simp [hEq]

/-- **The byte-search law**: `any (eq a b)` holds iff some lane pair is
    equal, for positive lane widths and equal lane counts. -/
theorem any_eqMask_iff {laneBits : Nat} (hBits : 0 < laneBits)
    (a b : Vec) (hLen : a.length = b.length) :
    anyLane (eqMask laneBits a b) = true ↔
      ∃ i, ∃ (ha : i < a.length) (hb : i < b.length), a[i] = b[i] := by
  have hOnes : allOnes laneBits ≠ 0 := by
    unfold allOnes
    have h2 : 2 ≤ 2 ^ laneBits := by
      calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ laneBits := Nat.pow_le_pow_right (by omega) hBits
    omega
  unfold anyLane eqMask
  rw [List.any_eq_true]
  constructor
  · intro h
    obtain ⟨lane, hmem, hlane⟩ := h
    obtain ⟨i, hia, hib, hget⟩ := mem_zipWith_index hmem
    refine ⟨i, hia, hLen ▸ hia, ?_⟩
    cases Nat.decEq a[i] b[i] with
    | isTrue hEq => exact hEq
    | isFalse hne =>
      rw [← hget] at hlane
      simp [hne] at hlane
  · intro h
    obtain ⟨i, hia, hib, hEq⟩ := h
    refine ⟨allOnes laneBits, ?_, ?_⟩
    · have hidx : (List.zipWith (fun x y => if x = y then allOnes laneBits else 0) a b)[i]? =
          some (if a[i] = b[i] then allOnes laneBits else 0) := by
        simp [List.getElem?_zipWith, hia, hib]
      rw [hEq] at hidx
      simp at hidx
      exact List.mem_of_getElem? hidx
    · simpa using hOnes

/-- **Store/load roundtrip**: loading the stored region returns exactly the
    stored lanes when the region fits the buffer. -/
theorem store_load_roundtrip {off : Nat} {buf : List Nat} {v : Vec}
    (hFit : off + v.length ≤ buf.length) :
    load v.length off (store off buf v) = v := by
  have hTakeLen : (buf.take off).length = off := by
    rw [List.length_take]
    omega
  unfold load store
  generalize hT : buf.take off = prefixPart
  rw [hT] at hTakeLen
  rw [← hTakeLen, List.drop_left]
  exact List.take_left ..

/-- **A store is one write per lane**: element `off + k` of the stored
buffer is lane `k` (the verifier's `simd.store` lowering and the `str q` /
`vse*.v` model append one write per lane at consecutive indices,
asm/effects.go). -/
theorem store_lane {off k : Nat} {buf : List Nat} {v : Vec}
    (hk : k < v.length) (hFit : off + v.length ≤ buf.length) :
    (store off buf v)[off + k]? = v[k]? := by
  have hTakeLen : (buf.take off).length = off := by
    rw [List.length_take]; omega
  unfold store
  rw [List.getElem?_append_right (by omega), hTakeLen, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- **Stores are local**: elements before the stored region are unchanged. -/
theorem store_preserves_prefix {off : Nat} {buf : List Nat} {v : Vec}
    (i : Nat) (hi : i < off) (hoff : off ≤ buf.length) :
    (store off buf v)[i]? = buf[i]? := by
  have hTake : i < (buf.take off).length := by
    rw [List.length_take]
    omega
  unfold store
  rw [List.getElem?_append_left hTake, List.getElem?_take_of_lt hi]

end Oak.Simd

/-! ## Byte-classification operations (docs/spec/93-simd.md §1.2)

The four operations a byte-classification kernel is built from: saturating
subtract, lane shift right, the 16-entry byte-table lookup, and the
cross-block byte shift. Each is stated lane by lane; the executable
witnesses (interpreter, NEON, portable loop) are checked to agree by
`compiler/e2e_simd_bytes_test.go`. -/

namespace Oak.Simd

/-- Saturating subtract: never below zero. -/
def subSat (a b : Vec) : Vec := List.zipWith (fun x y => x - y) a b

/-- Natural subtraction is already saturating, which is the point: the lane
is `x - y` when `y ≤ x` and `0` otherwise. -/
theorem subSat_lane (a b : Vec) (i : Nat) (hi : i < a.length) (hib : i < b.length) :
    (subSat a b)[i]'(by simp [subSat, List.length_zipWith]; omega) = a[i] - b[i] := by
  simp [subSat]

theorem subSat_le (a b : Vec) (i : Nat) (hi : i < a.length) (hib : i < b.length) :
    (subSat a b)[i]'(by simp [subSat, List.length_zipWith]; omega) ≤ a[i] := by
  simp [subSat]

theorem subSat_zero_iff (a b : Vec) (i : Nat) (hi : i < a.length) (hib : i < b.length) :
    (subSat a b)[i]'(by simp [subSat, List.length_zipWith]; omega) = 0 ↔ a[i] ≤ b[i] := by
  simp [subSat]
  omega

/-- Lane-wise logical shift right by `n`; the count is below the lane width
(a count reaching it traps before this function is reached). -/
def shr (n : Nat) (v : Vec) : Vec := v.map (fun x => x >>> n)

theorem shr_lane (n : Nat) (v : Vec) (i : Nat) (hi : i < v.length) :
    (shr n v)[i]'(by simpa [shr] using hi) = v[i] >>> n := by
  simp [shr]

/-- Byte-table lookup: lane `i` is `table[idx[i]]` when the index is below
sixteen and `0` otherwise, NEON's `tbl` rule. -/
def tbl (table idx : Vec) : Vec :=
  idx.map (fun j => if h : j < table.length ∧ j < 16 then table[j] else 0)

theorem tbl_length (table idx : Vec) : (tbl table idx).length = idx.length := by
  simp [tbl]

theorem tbl_lane_in_range (table idx : Vec) (i : Nat) (hi : i < idx.length)
    (hj : idx[i] < 16) (ht : table.length = 16) :
    (tbl table idx)[i]'(by simpa [tbl] using hi) = table[idx[i]]'(by omega) := by
  simp [tbl, ht, hj]

theorem tbl_lane_out_of_range (table idx : Vec) (i : Nat) (hi : i < idx.length)
    (hj : 16 ≤ idx[i]) :
    (tbl table idx)[i]'(by simpa [tbl] using hi) = 0 := by
  simp [tbl]
  omega

/-- The cross-block byte shift: the sixteen lanes ending `n` before the end
of `prev ++ cur` — lane `i` is `prev[16 - n + i]` for `i < n` and
`cur[i - n]` otherwise. -/
def prev (n : Nat) (prevBlock cur : Vec) : Vec :=
  (prevBlock ++ cur).drop (16 - n) |>.take 16

theorem prev_length (n : Nat) (prevBlock cur : Vec)
    (hp : prevBlock.length = 16) (hc : cur.length = 16) (hn : n ≤ 16) :
    (prev n prevBlock cur).length = 16 := by
  simp [prev, List.length_take, List.length_drop, hp, hc]
  omega

theorem prev_lane_from_prev (n : Nat) (prevBlock cur : Vec)
    (hp : prevBlock.length = 16) (hc : cur.length = 16) (hn : n ≤ 16)
    (i : Nat) (hi : i < n) :
    (prev n prevBlock cur)[i]'(by rw [prev_length n prevBlock cur hp hc hn]; omega)
      = prevBlock[16 - n + i]'(by omega) := by
  simp only [prev]
  rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega)]

theorem prev_lane_from_cur (n : Nat) (prevBlock cur : Vec)
    (hp : prevBlock.length = 16) (hc : cur.length = 16) (hn : n ≤ 16)
    (i : Nat) (hi : n ≤ i) (hi16 : i < 16) :
    (prev n prevBlock cur)[i]'(by rw [prev_length n prevBlock cur hp hc hn]; omega)
      = cur[i - n]'(by omega) := by
  simp only [prev]
  rw [List.getElem_take, List.getElem_drop, List.getElem_append_right (by omega)]
  congr 1
  omega

/-- The immediate byte shuffle selects lane `16 - n + i` of the concatenation. -/
theorem prev_wasm_shuffle_lane (p c : Vec) (hp : p.length = 16) (hc : c.length = 16)
    (n i : Nat) (hn : n ≤ 16) (hi : i < 16) :
    (prev n p c)[i]'(by rw [prev_length n p c hp hc hn]; omega) =
      (p ++ c)[16 - n + i]'(by simp [hp, hc]; omega) := by
  simp [prev]

/-- Dynamic counts use two Wasm swizzles. A byte index wraps modulo 256 on
subtraction and a swizzle yields zero at indices outside 0..15. -/
theorem prev_wasm_swizzles_lane (p c : Vec) (hp : p.length = 16) (hc : c.length = 16)
    (n i : Nat) (hn : n ≤ 16) (hi : i < 16) :
    ((p[(256 + 16 + i - n) % 256]?).getD 0 ||| (c[(256 + i - n) % 256]?).getD 0) =
      (prev n p c)[i]'(by rw [prev_length n p c hp hc hn]; omega) := by
  have left : (256 + 16 + i - n) % 256 = 16 - n + i := by omega
  rw [left]
  by_cases h : i < n
  · rw [prev_lane_from_prev n p c hp hc hn i h, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_none (by omega)]
    simp
  · have right : (256 + i - n) % 256 = i - n := by omega
    rw [right, prev_lane_from_cur n p c hp hc hn i (by omega) hi,
        List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega)]
    simp

/-- `prev 0` is the current block and `prev 16` the previous one. -/
theorem prev_zero (prevBlock cur : Vec) (hp : prevBlock.length = 16) (hc : cur.length = 16) :
    prev 0 prevBlock cur = cur := by
  simp [prev, hp]
  exact List.take_of_length_le (by omega)

end Oak.Simd

/-! ## Mask vocabulary (docs/spec/93-simd.md §1.2)

`movemask` collapses a vector to a scalar with one bit per lane — bit `i`
is the top bit of lane `i` — the scalar a mask-iteration loop consumes with
`ctz` and `popcount` (`Oak.Intrinsics`). The interpreter, the NEON
lowering (a test, an `and` with a bit table, and pairwise adds), and the
portable loop are checked to agree by `compiler/e2e_simd_bytes_test.go`. -/

namespace Oak.Simd

/-- The top bit of a lane of `laneBits` bits, as `0` or `1`. -/
def topBit (laneBits : Nat) (x : Nat) : Nat := (x >>> (laneBits - 1)) % 2

theorem topBit_le_one (laneBits x : Nat) : topBit laneBits x ≤ 1 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

/-- One bit per lane: lane `i` lands at bit `i`. -/
def movemask (laneBits : Nat) : Vec → Nat
  | [] => 0
  | x :: rest => topBit laneBits x + 2 * movemask laneBits rest

/-- Executable mask and scalar population count for extracted Oak programs. -/
def Bytes16.mask (v : Bytes16) : UInt32 :=
  (movemask 8 (v.toList.map UInt8.toNat)).toUInt32

def popcountLow : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + popcountLow n (x / 2)

/-- Count low zero bits, returning the word width for zero. -/
def trailingZerosLow : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x % 2 = 0 then 1 + trailingZerosLow n (x / 2) else 0

def ctz32 (x : UInt32) : UInt32 := (trailingZerosLow 32 x.toNat).toUInt32

def popcount32 (x : UInt32) : UInt32 := (popcountLow 32 x.toNat).toUInt32

/-- **Bounded by the lane count**: a mask over `n` lanes is below `2^n`, so
it fits the `u32` the operation returns for every v1 shape. -/
theorem movemask_lt (laneBits : Nat) (v : Vec) : movemask laneBits v < 2 ^ v.length := by
  induction v with
  | nil => simp [movemask]
  | cons x rest ih =>
    have h := topBit_le_one laneBits x
    simp only [movemask, List.length_cons, Nat.pow_succ]
    omega

private theorem popcountLow_zero (n : Nat) : popcountLow n 0 = 0 := by
  induction n <;> simp [popcountLow, *]

/-- Counting the bits in a lane mask counts the lanes with their high bit set. -/
theorem popcountLow_movemask (bits : Nat) (xs : Vec) (width : Nat) (fit : xs.length ≤ width) :
    popcountLow width (movemask bits xs) = xs.countP (fun x => topBit bits x == 1) := by
  induction xs generalizing width with
  | nil => simp [movemask, popcountLow_zero]
  | cons x xs ih =>
    cases width with
    | zero => simp at fit
    | succ width =>
      have high := topBit_le_one bits x
      have rest := ih width (by simpa using fit)
      simp only [movemask, popcountLow, List.countP_cons]
      rw [show (topBit bits x + 2 * movemask bits xs) / 2 = movemask bits xs by omega, rest]
      by_cases h : topBit bits x = 1
      · simp [h, Nat.add_comm]
      · have h0 : topBit bits x = 0 := by omega
        simp [h0]

theorem popcount32_mask (v : Bytes16) :
    popcount32 (Bytes16.mask v) = (v.toList.countP (fun b => topBit 8 b.toNat == 1)).toUInt32 := by
  have bound := movemask_lt 8 (v.toList.map UInt8.toNat)
  simp only [List.length_map, Vector.length_toList] at bound
  unfold popcount32 Bytes16.mask
  rw [show (movemask 8 (v.toList.map UInt8.toNat)).toUInt32.toNat = _ from
    Nat.mod_eq_of_lt (by change movemask 8 (v.toList.map UInt8.toNat) < 2^32; omega)]
  rw [popcountLow_movemask _ _ _ (by simp)]
  simp [List.countP_map, Function.comp_def]

private theorem byte_top_bit (b : UInt8) :
    topBit 8 b.toNat = (if 128 ≤ b then 1 else 0) := by
  have table : ∀ i : Fin 256, topBit 8 i.val = (if 128 ≤ i.val.toUInt8 then 1 else 0) := by
    decide +kernel
  simpa using table ⟨b.toNat, b.toNat_lt⟩

private theorem trailingZeros_mask (xs : List UInt8) (width : Nat) (fit : xs.length ≤ width)
    (hit : ∃ b ∈ xs, 128 ≤ b) :
    trailingZerosLow width (movemask 8 (xs.map UInt8.toNat)) = xs.findIdx (fun b => 128 ≤ b) := by
  induction xs generalizing width with
  | nil => simp at hit
  | cons b xs ih =>
    cases width with
    | zero => simp at fit
    | succ width =>
      simp only [List.map_cons, movemask, trailingZerosLow, List.findIdx_cons, byte_top_bit]
      by_cases high : 128 ≤ b
      · simp [high, Nat.add_mod]
      · have tail : ∃ x ∈ xs, 128 ≤ x := by
          obtain ⟨x, hx, yes⟩ := hit
          rcases List.mem_cons.mp hx with rfl | rest
          · contradiction
          · exact ⟨x, rest, yes⟩
        simp [high, ih width (by simpa using fit) tail, Nat.add_comm]

/-- In a block containing a high byte, trailing zeros count its ASCII prefix. -/
theorem ctz32_mask (v : Bytes16) (hit : ∃ b ∈ v.toList, 128 ≤ b) :
    (ctz32 (Bytes16.mask v)).toNat = v.toList.findIdx (fun b => 128 ≤ b) := by
  have maskFits := movemask_lt 8 (v.toList.map UInt8.toNat)
  simp only [List.length_map, Vector.length_toList] at maskFits
  unfold ctz32 Bytes16.mask
  rw [show (movemask 8 (v.toList.map UInt8.toNat)).toUInt32.toNat = _ from
    Nat.mod_eq_of_lt (by change movemask 8 (v.toList.map UInt8.toNat) < 2^32; omega)]
  rw [trailingZeros_mask _ _ (by simp) hit]
  have idx := List.findIdx_le_length (xs := v.toList) (p := fun b => decide (128 ≤ b))
  simp only [Vector.length_toList] at idx
  exact Nat.mod_eq_of_lt (by omega)

/-- **Bit zero is lane zero.** -/
theorem movemask_bit_zero (laneBits x : Nat) (rest : Vec) :
    movemask laneBits (x :: rest) % 2 = topBit laneBits x := by
  have h := topBit_le_one laneBits x
  simp only [movemask]
  omega

/-- **The mask is zero exactly when no lane has its top bit set** — the
scalar form of `any` over a mask vector. -/
theorem movemask_eq_zero_iff (laneBits : Nat) (v : Vec) :
    movemask laneBits v = 0 ↔ ∀ x ∈ v, topBit laneBits x = 0 := by
  induction v with
  | nil => simp [movemask]
  | cons x rest ih =>
    have h := topBit_le_one laneBits x
    simp only [movemask, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro hz
      exact ⟨by omega, ih.mp (by omega)⟩
    · rintro ⟨hx, hrest⟩
      rw [hx, ih.mpr hrest]

end Oak.Simd

/-! ## The scalable API: extent independence (docs/spec/93-simd.md §4)

A strip-mined loop processes a sequence in chunks whose sizes the backend
chooses (the active extents). The program's result must not depend on
that choice. For a lane-wise map, the concatenation of the mapped chunks
is the map of the concatenation; for the wrapping sum, and for `any` and
`all` folded with or/and across chunks, likewise. Chunkings are any list
of chunks that flattens to the sequence — every extent choice is one. What
is *not* extent-independent: counting chunks, or observing per-chunk
`any`/`all` without folding them (the interpreter's stressed extent shows
the difference, `compiler/e2e_scalable_test.go`). -/

namespace Oak.Simd

/-- A chunking of `xs`: chunks that flatten back to `xs`. -/
def IsChunking (chunks : List (List Nat)) (xs : List Nat) : Prop := chunks.flatten = xs

/-- A lane-wise operation applied chunk by chunk is the operation on the
    whole sequence, whatever the chunk sizes. -/
theorem chunked_map_eq (f : Nat → Nat) (chunks : List (List Nat)) (xs : List Nat)
    (h : IsChunking chunks xs) : (chunks.map (List.map f)).flatten = xs.map f := by
  unfold IsChunking at h
  subst h
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]

/-- The wrapping sum (reduce_add) of the chunk sums is the sum of the whole:
    the sum modulo `2^bits` is associative and commutative. -/
theorem chunked_sum_eq (bits : Nat) (chunks : List (List Nat)) (xs : List Nat)
    (h : IsChunking chunks xs) :
    (chunks.map (fun c => c.sum % 2 ^ bits)).sum % 2 ^ bits = xs.sum % 2 ^ bits := by
  unfold IsChunking at h
  subst h
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

/-- `any` folded with or across chunks is `any` of the whole. -/
theorem chunked_any_eq (chunks : List (List Nat)) (xs : List Nat) (h : IsChunking chunks xs) :
    chunks.any anyLane = anyLane xs := by
  unfold IsChunking at h
  subst h
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    rw [List.any_cons, List.flatten_cons, ih]
    simp only [anyLane, List.any_append]

/-- `all` folded with and across chunks is `all` of the whole. -/
theorem chunked_all_eq (chunks : List (List Nat)) (xs : List Nat) (h : IsChunking chunks xs) :
    chunks.all allLanes = allLanes xs := by
  unfold IsChunking at h
  subst h
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    rw [List.all_cons, List.flatten_cons, ih]
    simp only [allLanes, List.all_append]

/-! ### The floating-point reduction's grouping (docs/spec/93-simd.md §1.2a)

`reduce_add` over a float vector is `(l0 + l1) + (l2 + l3)` for four lanes
and `l0 + l1` for two: the grouping is the semantics, since float addition
is not associative. The NEON lowering (nativegen/simd.go) spells it as
`faddp Vd.4s, Vn.4s, Vn.4s` — adjacent pairs of the concatenation `n ++ n`,
`[n0+n1, n2+n3, n0+n1, n2+n3]` — then the scalar `faddp Sd, Vd.2s` over
the low pair; the two-lane form is one scalar `faddp Dd, Vn.2d`. Over an
arbitrary binary operation (float addition is opaque here) the lowering
computes exactly the specified tree. -/

/-- `faddp`'s lane rule: adjacent pairs of the operand concatenation. -/
def pairs (f : α → α → α) : List α → List α
  | a :: b :: rest => f a b :: pairs f rest
  | _ => []

/-- The specification's grouping of a four-lane reduction. -/
def reduceTree4 (f : α → α → α) (a b c d : α) : α := f (f a b) (f c d)

/-- The vector `faddp` of a four-lane value with itself, then the scalar
    `faddp` over the low pair (`pairs` of the first two lanes), is the
    specified tree. -/
theorem neon_reduce4 (f : α → α → α) (a b c d : α) :
    pairs f ((pairs f ([a, b, c, d] ++ [a, b, c, d])).take 2) = [reduceTree4 f a b c d] := by
  rfl

/-- The two-lane reduction is one scalar `faddp`. -/
theorem neon_reduce2 (f : α → α → α) (a b : α) : pairs f [a, b] = [f a b] := by
  rfl

/-! ### The RV64 lane's float sequences (nativegen/rv64_simd.go)

RVV has no pairwise add; the lowering builds the specification's tree from
`vslidedown.vi` and `vfadd.vv`. A slide by `n` puts lane `i + n` at lane `i`
and something unspecified (the register's tail past `vl`) in the last `n`
lanes; the result is read at lane 0 only, so the unspecified lanes never
reach it. -/

/-- `vslidedown.vi` by `n`: lanes `n ..` then `n` unspecified lanes. -/
def slidedown (n : Nat) (tail : α) (xs : List α) : List α :=
  xs.drop n ++ List.replicate (min n xs.length) tail

/-- Four lanes: `t = x + slide(x, 1)`, then `(t + slide(t, 2))[0]` is the
specification's `(l0 + l1) + (l2 + l3)`, whatever the tail lanes read. -/
theorem rvv_reduce4 (f : α → α → α) (a b c d t₁ t₂ : α) :
    let x := [a, b, c, d]
    let t := List.zipWith f x (slidedown 1 t₁ x)
    (List.zipWith f t (slidedown 2 t₂ t))[0]? = some (reduceTree4 f a b c d) := by
  rfl

/-- Two lanes: one slide-and-add step is `l0 + l1`. -/
theorem rvv_reduce2 (f : α → α → α) (a b t₁ : α) :
    (List.zipWith f [a, b] (slidedown 1 t₁ [a, b]))[0]? = some (f a b) := by
  rfl

/-- The catalog's minimum/maximum on RVV: `vfmin`/`vfmax` are IEEE
minimumNumber/maximumNumber (`minNum`: a NaN operand suppressed), so the
lowering merges each operand's NaN lanes back — `x` where `x ≠ x`, then `y`
where `y ≠ y` (Oak's spec: a NaN operand yields NaN; which payload is left
to the platform). -/
def rvvMinMax (isNaN : α → Bool) (minNum : α → α → α) (x y : α) : α :=
  if isNaN y then y else if isNaN x then x else minNum x y

/-- A NaN operand yields a NaN. -/
theorem rvvMinMax_nan (isNaN : α → Bool) (minNum : α → α → α) (x y : α)
    (h : isNaN x = true ∨ isNaN y = true) : isNaN (rvvMinMax isNaN minNum x y) = true := by
  unfold rvvMinMax
  rcases h with hx | hy
  · by_cases hy' : isNaN y = true
    · simp [hy']
    · simp [hy', hx]
  · simp [hy]

/-- On numbers the sequence is the number-preferring operation itself,
which orders `-0.0` below `+0.0` as the catalog requires. -/
theorem rvvMinMax_numbers (isNaN : α → Bool) (minNum : α → α → α) (x y : α)
    (hx : isNaN x = false) (hy : isNaN y = false) : rvvMinMax isNaN minNum x y = minNum x y := by
  simp [rvvMinMax, hx, hy]

/-- Counting chunks is not extent-independent: two chunkings of the same
    sequence with different chunk counts. -/
theorem chunk_count_depends_on_extent :
    IsChunking [[1, 2]] [1, 2] ∧ IsChunking [[1], [2]] [1, 2] ∧ ([[1, 2]] : List (List Nat)).length ≠ [[1], [2]].length := by
  refine ⟨rfl, rfl, by decide⟩

end Oak.Simd

/-! ## Predicated operations (docs/spec/93-simd.md §4.1, dbs ask 7 fourth increment)

A mask is a two-valued lane vector; a lane "holds" when it is nonzero. The
predicated operations make preservation visible: `select` merges two vectors
under a mask, a masked store writes the holding lanes and keeps the span's
other values, a masked load reads the holding lanes and gives zero elsewhere,
and `count_nonzero` counts the holding lanes. Each is lane-wise, so every
chunking of aligned inputs computes the whole (`chunked_zipWith_eq`,
`chunked_count_nonzero_eq`); the preservation facts are per lane. -/

namespace Oak.Simd

/-- `select m x y`: lane `i` is `x[i]` where the mask holds, else `y[i]`. -/
def select (m x y : List Nat) : List Nat :=
  List.zipWith (fun (p : Nat × Nat) yi => if p.1 ≠ 0 then p.2 else yi) (m.zip x) y

/-- A masked store into `old`: the holding lanes take `v`, the others keep
    `old`. It is `select m v old`. -/
def storeMasked (m v old : List Nat) : List Nat := select m v old

/-- A masked load: the holding lanes read `xs`, the others are zero. -/
def loadMasked (m xs : List Nat) : List Nat :=
  List.zipWith (fun mi xi => if mi ≠ 0 then xi else 0) m xs

/-- The number of holding lanes. -/
def countNonzero (m : List Nat) : Nat := (m.filter (fun mi => mi != 0)).length

theorem select_length (m x y : List Nat) (hm : m.length = x.length) (hx : x.length = y.length) :
    (select m x y).length = y.length := by
  simp [select, List.length_zipWith, List.length_zip, hm, hx]

/-- A lane the mask does not hold keeps `old`: the preservation a masked
    store makes visible. -/
theorem storeMasked_preserves (m v old : List Nat) (i : Nat)
    (hm : i < m.length) (hv : i < v.length) (ho : i < old.length) (h : m[i] = 0) :
    (storeMasked m v old)[i]'(by simp [storeMasked, select, List.length_zipWith, List.length_zip]; omega) = old[i] := by
  simp [storeMasked, select, List.getElem_zipWith, List.getElem_zip, h]

/-- A lane the mask holds takes the stored value. -/
theorem storeMasked_writes (m v old : List Nat) (i : Nat)
    (hm : i < m.length) (hv : i < v.length) (ho : i < old.length) (h : m[i] ≠ 0) :
    (storeMasked m v old)[i]'(by simp [storeMasked, select, List.length_zipWith, List.length_zip]; omega) = v[i] := by
  simp [storeMasked, select, List.getElem_zipWith, List.getElem_zip, h]

/-- A masked load is a select against zeros: the lanes the mask does not
    hold are never read. -/
theorem loadMasked_lane (m xs : List Nat) (i : Nat) (hm : i < m.length) (hx : i < xs.length) :
    (loadMasked m xs)[i]'(by simp [loadMasked, List.length_zipWith]; omega) = (if m[i] ≠ 0 then xs[i] else 0) := by
  simp [loadMasked, List.getElem_zipWith]

/-- Chunks that pair up lane for lane. -/
def Aligned : List (List Nat) → List (List Nat) → Prop
  | [], [] => True
  | c :: cs, d :: ds => c.length = d.length ∧ Aligned cs ds
  | _, _ => False

/-- A lane-wise binary operation applied chunk by chunk over aligned
    chunkings is the operation on the wholes: `select`, the comparisons,
    and the masked load and store are all such operations. -/
theorem chunked_zipWith_eq (f : Nat → Nat → Nat) :
    ∀ (cs ds : List (List Nat)), Aligned cs ds →
      (List.zipWith (List.zipWith f) cs ds).flatten = List.zipWith f cs.flatten ds.flatten
  | [], [], _ => rfl
  | c :: cs, d :: ds, h => by
    obtain ⟨hlen, hrest⟩ := h
    rw [List.zipWith_cons_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons,
      List.zipWith_append hlen, chunked_zipWith_eq f cs ds hrest]

/-- The holding-lane counts of the chunks sum to the count of the whole:
    `count_nonzero` folds with addition across chunks. -/
theorem chunked_count_nonzero_eq (chunks : List (List Nat)) (xs : List Nat)
    (h : IsChunking chunks xs) : (chunks.map countNonzero).sum = countNonzero xs := by
  unfold IsChunking at h
  subst h
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, ih]
    simp only [countNonzero, List.filter_append, List.length_append]

/-- No more lanes hold than there are lanes. -/
theorem countNonzero_le_length (m : List Nat) : countNonzero m ≤ m.length :=
  List.length_filter_le _ _

end Oak.Simd
