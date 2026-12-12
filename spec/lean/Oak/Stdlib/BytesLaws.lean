import Oak.Stdlib.BytesOrderWords

/-!
# Oak.Stdlib.BytesLaws — laws of the extracted `bytes` package

`BytesExtracted.lean` is generated from `stdlib/bytes.oak`. These theorems are
about the extracted array-value semantics. The extractor and compiler
correspondence described by `docs/spec/95-extraction.md` remains trusted;
these are not implementation-refinement or runtime aliasing proofs.
-/

namespace Oak.Stdlib.Bytes

/-- `bytes.range_fits` is the core prelude's `index_range_fits` under its
package name: one definition, two spellings. -/
theorem range_fits_eq_index_range_fits (length offset width : UInt32) (fuel : Nat) :
    range_fits length offset width fuel = range_fits_impl length offset width fuel := by
  simp [range_fits]

/-- An offset beyond the logical length is rejected without ever forming the
potentially wrapping sum `offset + width`. -/
theorem range_fits_offset_past_end (length offset width : UInt32) (fuel : Nat)
    (h : offset > length) :
    range_fits length offset width fuel = some false := by
  simp [range_fits, range_fits_impl, h]

/-- A zero-width range at the end is valid. -/
theorem range_fits_empty_at_end (length : UInt32) (fuel : Nat) :
    range_fits length length 0 fuel = some true := by
  simp [range_fits, range_fits_impl]

/-- A short destination is rejected before the copy loop and is returned
byte-for-byte unchanged, independently of the available loop fuel. -/
theorem copy_short_atomic (dst src : Array UInt8) (fuel : Nat)
    (h : dst.size.toUInt32 < src.size.toUInt32) :
    copy_into dst src fuel = some (.Err .DestinationTooSmall, dst) := by
  simp [copy_into, h]

/-- Different logical lengths compare unequal without entering the comparison
loop, independently of the available loop fuel. -/
theorem equal_length_mismatch (left right : Array UInt8) (fuel : Nat)
    (h : left.size.toUInt32 ≠ right.size.toUInt32) :
    equal left right fuel = some false := by
  simp [equal, h]

/-- Searching an empty byte sequence completes immediately and reports ordinary
absence. One fuel step is enough to evaluate the loop guard. -/
theorem find_empty (needle : UInt8) (fuel : Nat) :
    find #[] needle (fuel + 1) = some .None := by
  simp [find, find.loop1, find.loop2]

/-- A scan that advances one index at a time needs fuel only through its first
stopping position, including the final guard evaluation. -/
theorem scan_to (loop : UInt32 → Nat → Option UInt32) (advance : UInt32 → Bool)
    (step : ∀ i f, loop i (f + 1) = if advance i then loop (i + 1) f else some i)
    (k : UInt32) (hprefix : ∀ j < k, advance j = true) (stop : advance k = false)
    (fuel : Nat) (i : UInt32) (hi : i ≤ k) (hf : k.toNat - i.toNat < fuel) :
    loop i fuel = some k := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [step]
    by_cases heq : i = k
    · simp [heq, stop]
    · have hlt := UInt32.lt_of_le_of_ne hi heq
      have hnat := UInt32.lt_iff_toNat_lt.mp hlt
      have hnext : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        have hk := k.toNat_lt
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hprefix i hlt, ↓reduceIte]
      apply ih
      · rw [UInt32.le_iff_toNat_le, hnext]; omega
      · rw [hnext]; omega

/-- A clear vector cannot contain a match in any of its sixteen lanes. -/
private theorem no_lane (src : Array UInt8) (needle : UInt8) (base : UInt32)
    (h : Simd.Bytes16.any (Simd.Bytes16.eqMask (Simd.Bytes16.load src base)
      (Simd.Bytes16.splat needle)) = false) (i : Nat) (hi : i < 16) :
    src.getD (base.toNat + i) 0 ≠ needle := by
  simp [Simd.Bytes16.any, Vector.any_eq_false] at h
  simpa [Simd.Bytes16.eqMask, Simd.Bytes16.load, Simd.Bytes16.splat,
    Array.getD_eq_getD_getElem?] using h i hi

/-- A zero XOR reduction means every corresponding byte in the block agrees. -/
private theorem clear_xor_lane (a b : Array UInt8) (i : UInt32) (lane : Nat) (hl : lane < 16)
    (clear : Simd.Bytes16.any (Simd.Bytes16.xorMask (Simd.Bytes16.load a i)
      (Simd.Bytes16.load b i)) = false) : a.getD (i.toNat + lane) 0 = b.getD (i.toNat + lane) 0 := by
  simp only [Simd.Bytes16.any, Vector.any_eq_false] at clear
  have zero : a.getD (i.toNat + lane) 0 ^^^ b.getD (i.toNat + lane) 0 = 0 := by
    simpa [Simd.Bytes16.xorMask, Simd.Bytes16.load, Array.getD_eq_getD_getElem?] using clear lane hl
  exact UInt8.xor_eq_zero_iff.mp zero

-- Every skipped block is within the logical view and ends at or before
-- its first differing byte. The scalar loop can resume at that boundary.
private theorem equal_blocks (a b : Array UInt8) (n k : UInt32) (hk : k ≤ n)
    (stop : k = n ∨ a.getD k.toNat 0 ≠ b.getD k.toNat 0) (fuel : Nat) (i : UInt32)
    (hi : i ≤ k) (hf : k.toNat - i.toNat < fuel) :
    ∃ p, prefix_len.loop1 a b n i fuel = some p ∧ p ≤ k := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [prefix_len.loop1]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases room16 : (16 : UInt32) ≤ n ∧ i ≤ n - 16
    · simp only [if_pos room16, block_equal,
        pure_bind, Bool.not_eq_true']
      split
      · rename_i clear
        have ik := UInt32.le_iff_toNat_le.mp hi
        have kn := UInt32.le_iff_toNat_le.mp hk
        have room := UInt32.le_iff_toNat_le.mp room16.2
        rw [UInt32.toNat_sub_of_le _ _ room16.1] at room
        change i.toNat ≤ n.toNat - 16 at room
        have atLeast : 16 ≤ n.toNat := UInt32.le_iff_toNat_le.mp room16.1
        have next : (i + 16).toNat = i.toNat + 16 := by
          rw [UInt32.toNat_add, show (16 : UInt32).toNat = 16 by decide]
          have := n.toNat_lt
          exact Nat.mod_eq_of_lt (by omega)
        have keep : i.toNat + 16 ≤ k.toNat := by
          by_cases enough : i.toNat + 16 ≤ k.toNat
          · exact enough
          · exfalso
            rcases stop with rfl | different
            · omega
            · have lane := clear_xor_lane a b i (k.toNat - i.toNat) (by omega) clear
              rw [show i.toNat + (k.toNat - i.toNat) = k.toNat by omega] at lane
              exact different lane
        exact ih _ (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
      · exact ⟨i, rfl, hi⟩
    · exact ⟨i, by simp [room16], hi⟩

/-- The block scan and scalar tail return the first differing byte, or the
limit if the entire shared prefix agrees. -/
private theorem prefix_len_at_stop (left right : Array UInt8) (n k : UInt32) (fuel : Nat)
    (hk : k ≤ n) (hprefix : ∀ j : UInt32, j < k → left.getD j.toNat 0 = right.getD j.toNat 0)
    (stop : k = n ∨ left.getD k.toNat 0 ≠ right.getD k.toNat 0) (hf : k.toNat < fuel) :
    prefix_len left right n fuel = some k := by
  obtain ⟨p, blocks, pk⟩ := equal_blocks left right n k hk stop fuel 0 UInt32.zero_le (by simpa using hf)
  have run := scan_to (prefix_len.loop2 left right n)
    (fun j => decide (j < n) && (left.getD j.toNat 0 == right.getD j.toNat 0))
    (fun _ _ => rfl) k (fun j hj => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (UInt32.lt_of_lt_of_le hj hk), beq_iff_eq.mpr (hprefix j hj)⟩)
    (by rcases stop with h | h
        · simp [h]
        · exact Bool.and_eq_false_iff.mpr (.inr (beq_eq_false_iff_ne.mpr h)))
    fuel p pk (by omega)
  simp [prefix_len, blocks, run]

/-- For equal logical lengths, the first unequal index decides equality.
When every byte agrees, the stopping index is the length. -/
theorem equal_at_stop (left right : Array UInt8) (k : UInt32) (fuel : Nat)
    (hlen : left.size.toUInt32 = right.size.toUInt32) (hk : k ≤ left.size.toUInt32)
    (hprefix : ∀ j : UInt32, j < k → left.getD j.toNat 0 = right.getD j.toNat 0)
    (stop : k = left.size.toUInt32 ∨ left.getD k.toNat 0 ≠ right.getD k.toNat 0)
    (hf : k.toNat < fuel) :
    equal left right fuel = some (k == left.size.toUInt32) := by
  have run := prefix_len_at_stop left right left.size.toUInt32 k fuel hk hprefix stop hf
  simp [equal, ← hlen, run]

/-- The vector scan stops at or before the first matching byte: a clear
sixteen-byte block cannot contain it. -/
private theorem find_blocks (src : Array UInt8) (needle : UInt8) (n k : UInt32)
    (hk : k ≤ n) (stop : k = n ∨ src.getD k.toNat 0 = needle)
    (fuel : Nat) (i : UInt32) (hi : i ≤ k) (hf : k.toNat - i.toNat < fuel) :
    ∃ p, find.loop1 src n (Simd.Bytes16.splat needle) i fuel = some p ∧ p ≤ k := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [find.loop1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    by_cases room : n ≥ 16 ∧ i ≤ n - 16
    · by_cases clear : Simd.Bytes16.any (Simd.Bytes16.eqMask (Simd.Bytes16.load src i)
        (Simd.Bytes16.splat needle)) = false
      · have guard : (n ≥ 16 ∧ i ≤ n - 16) ∧ Simd.Bytes16.any
            (Simd.Bytes16.eqMask (Simd.Bytes16.load src i)
              (Simd.Bytes16.splat needle)) = false := ⟨room, clear⟩
        simp only [guard]
        have ik := UInt32.le_iff_toNat_le.mp hi
        have kn := UInt32.le_iff_toNat_le.mp hk
        have atLeast : 16 ≤ n.toNat := UInt32.le_iff_toNat_le.mp room.1
        have roomNat := UInt32.le_iff_toNat_le.mp room.2
        rw [UInt32.toNat_sub_of_le _ _ room.1] at roomNat
        change i.toNat ≤ n.toNat - 16 at roomNat
        have next : (i + 16).toNat = i.toNat + 16 := by
          rw [UInt32.toNat_add, show (16 : UInt32).toNat = 16 by decide]
          have := n.toNat_lt
          exact Nat.mod_eq_of_lt (by omega)
        have keep : i.toNat + 16 ≤ k.toNat := by
          by_cases enough : i.toNat + 16 ≤ k.toNat
          · exact enough
          · exfalso
            have hkne : k ≠ n := by
              intro h
              subst h
              omega
            have hit := stop.resolve_left hkne
            have lane := no_lane src needle i clear (k.toNat - i.toNat) (by omega)
            rw [show i.toNat + (k.toNat - i.toNat) = k.toNat by omega] at lane
            exact lane hit
        obtain ⟨p, run, pk⟩ := ih (i + 16)
          (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
        exact ⟨p, run, pk⟩
      · exact ⟨i, by simp [room, clear], hi⟩
    · exact ⟨i, by simp [room], hi⟩

/-- A match returns its first index. Reaching the logical length after a
match-free prefix returns None. Both cases need only k + 1 fuel. -/
theorem find_at_stop (src : Array UInt8) (needle : UInt8) (k : UInt32) (fuel : Nat)
    (hk : k ≤ src.size.toUInt32)
    (hprefix : ∀ j : UInt32, j < k → src.getD j.toNat 0 ≠ needle)
    (stop : k = src.size.toUInt32 ∨ src.getD k.toNat 0 = needle)
    (hf : k.toNat < fuel) :
    find src needle fuel = some (if k == src.size.toUInt32 then .None else .Some k) := by
  let n := src.size.toUInt32
  obtain ⟨p, blocks, pk⟩ := find_blocks src needle n k hk stop fuel 0
    UInt32.zero_le (by simpa using hf)
  have run := scan_to (find.loop2 src needle n)
    (fun j => decide (j < n) && (src.getD j.toNat 0 != needle))
    (fun _ _ => rfl) k (fun j hj => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (UInt32.lt_of_lt_of_le hj hk), bne_iff_ne.mpr (hprefix j hj)⟩)
    (by rcases stop with h | h <;> simp [n, h])
    fuel p pk (by
      have hpk := UInt32.le_iff_toNat_le.mp pk
      omega)
  dsimp [n] at blocks run
  simp [find, blocks, run]

/-- Copying an empty byte sequence succeeds without changing the destination.
One fuel step is enough to evaluate the loop guard. -/
theorem copy_empty (dst : Array UInt8) (fuel : Nat) :
    copy_into dst #[] (fuel + 1) = some (.Ok 0, dst) := by
  simp [copy_into, copy_into.loop1]

/-- A rejected offset copy returns every destination byte unchanged. The
hypothesis is the exact guard computed by the extracted Oak implementation. -/
theorem copy_at_failure_atomic (dst src : Array UInt8) (offset : UInt32)
    (fuel : Nat)
    (h : range_fits dst.size.toUInt32 offset src.size.toUInt32 fuel =
      some false) :
    copy_at dst offset src fuel = some (.Err .OutOfBounds, dst) := by
  simp [copy_at, h]

/-- An invalid destination range prevents either overlap loop from starting,
so a failed move returns the complete original storage. -/
theorem move_invalid_destination_atomic (storage : Array UInt8)
    (dst src count : UInt32) (fuel : Nat)
    (h : dst > storage.size.toUInt32) :
    move_within storage dst src count fuel =
      some (.Err .OutOfBounds, storage) := by
  simp [move_within, range_fits, range_fits_impl, h]

/-- Empty byte sequences are `Equal`. One fuel step evaluates the loop
guard, independently of the remaining budget. -/
theorem order_empty (fuel : Nat) :
    order #[] #[] (fuel + 1) = some .Equal := by
  simp [order, prefix_len, prefix_len.loop1, prefix_len.loop2]

/-- Empty byte sequences compare equal in the integer spelling too. -/
theorem compare_empty (fuel : Nat) :
    compare #[] #[] (fuel + 1) = some 0 := by
  simp [compare, order, prefix_len, prefix_len.loop1, prefix_len.loop2]

/-- `compare` is the -1, 0, 1 spelling of `order`: one scan, two result types. -/
theorem compare_eq_order (left right : Array UInt8) (fuel : Nat) :
    compare left right fuel = (order left right fuel).map (fun o =>
      match o with | .Less => (-1 : Int32) | .Equal => 0 | .Greater => 1) := by
  simp only [compare, Option.pure_def, Option.bind_eq_bind]
  cases order left right fuel with
  | none => rfl
  | some o => cases o <;> rfl

/-- Lexicographic order, characterized at the first deciding index. With `k`
the first index at which the bytes differ (or the shorter length when one
sequence is a prefix of the other), `order` is the unsigned order of the two
bytes at `k`, or else the order of the lengths. An index of `k` needs at most
`k + 1` loop-fuel steps. -/
theorem order_at_stop (left right : Array UInt8) (k : UInt32) (fuel : Nat)
    (hk : k ≤ (if left.size.toUInt32 < right.size.toUInt32 then left.size.toUInt32
      else right.size.toUInt32))
    (hprefix : ∀ j : UInt32, j < k → left.getD j.toNat 0 = right.getD j.toNat 0)
    (stop : k = (if left.size.toUInt32 < right.size.toUInt32 then left.size.toUInt32
        else right.size.toUInt32) ∨ left.getD k.toNat 0 ≠ right.getD k.toNat 0)
    (hf : k.toNat < fuel) :
    order left right fuel = some
      (if k < (if left.size.toUInt32 < right.size.toUInt32 then left.size.toUInt32
          else right.size.toUInt32) then
        (if left.getD k.toNat 0 < right.getD k.toNat 0 then .Less else .Greater)
      else if left.size.toUInt32 < right.size.toUInt32 then .Less
      else if left.size.toUInt32 = right.size.toUInt32 then .Equal
      else .Greater) := by
  let n := if left.size.toUInt32 < right.size.toUInt32 then left.size.toUInt32
    else right.size.toUInt32
  change k ≤ n at hk
  change k = n ∨ _ at stop
  simp only [order, decide_eq_true_eq]
  have common : (if left.size.toUInt32 < right.size.toUInt32 then left.size.toUInt32
    else right.size.toUInt32) = n := rfl
  simp only [common, Bool.and_eq_true, decide_eq_true_eq]
  by_cases short : 8 ≤ n ∧ n ≤ 16
  · have eight : (8 : UInt32).toNat = 8 := by decide
    have n8 : 8 ≤ n.toNat := UInt32.le_iff_toNat_le.mp short.1
    have n16 : n.toNat ≤ 16 := UInt32.le_iff_toNat_le.mp short.2
    have tail : (n-8).toNat = n.toNat - 8 := by
      rw [UInt32.toNat_sub_of_le _ _ short.1, eight]
    have bound (s : Array UInt8) (h : n ≤ s.size.toUInt32) : n.toNat ≤ s.size :=
      Nat.le_trans (UInt32.le_iff_toNat_le.mp h) (Nat.mod_le _ _)
    have la := bound left (by
      dsimp [n]
      split <;> first | exact UInt32.le_refl _ | exact UInt32.not_lt.mp (by assumption))
    have rb := bound right (by
      dsimp [n]
      split <;> first | exact UInt32.le_refl _ | exact UInt32.le_of_lt (by assumption))
    have read (s : Array UInt8) (h : n.toNat ≤ s.size) (i : UInt32) (hi : i.toNat+8 ≤ n.toNat) :=
      OrderWords.word_read s i fuel (by omega)
    have headRoom : (0 : UInt32).toNat+8 ≤ n.toNat := n8
    have tailRoom : (n-8).toNat+8 ≤ n.toNat := by omega
    simp only [short,
      read left la 0 headRoom, read right rb 0 headRoom, read left la _ tailRoom,
      read right rb _ tailRoom, tail, UInt32.reduceToNat, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    have eq : ∀ j < k.toNat, left.getD j 0 = right.getD j 0 := by
      intro j hj
      have jw : j.toUInt32.toNat = j := Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)
      simpa [jw] using hprefix j.toUInt32 (UInt32.lt_iff_toNat_lt.mpr (by omega))
    by_cases done : k = n
    · subst k
      obtain ⟨first, last⟩ := OrderWords.equal_windows left right _ n8 eq
      simp [first, last]
    · have inside := UInt32.lt_of_le_of_ne hk done
      have diff := stop.resolve_left done
      have kn := UInt32.lt_iff_toNat_lt.mp inside
      by_cases lt : left.getD k.toNat 0 < right.getD k.toNat 0
      · rcases OrderWords.less_windows left right _ _ n16 kn eq lt with first | ⟨first, last⟩
        · simp [-Array.getD_eq_getD_getElem?, inside, lt, first, UInt64.ne_of_lt first]
        · simp [-Array.getD_eq_getD_getElem?, inside, lt, first, last, UInt64.ne_of_lt last]
      · have gt : right.getD k.toNat 0 < left.getD k.toNat 0 :=
          UInt8.lt_of_le_of_ne (UInt8.not_lt.mp lt) (Ne.symm diff)
        rcases OrderWords.less_windows right left _ _ n16 kn (fun j hj => (eq j hj).symm) gt with
          first | ⟨first, last⟩
        · simp [-Array.getD_eq_getD_getElem?, inside, lt, Ne.symm (UInt64.ne_of_lt first),
            UInt64.not_lt.mpr (UInt64.le_of_lt first)]
        · simp [-Array.getD_eq_getD_getElem?, inside, lt, first.symm, Ne.symm (UInt64.ne_of_lt last),
            UInt64.not_lt.mpr (UInt64.le_of_lt last)]
  · have run := prefix_len_at_stop left right n k fuel hk hprefix stop hf
    simp [short, run]

/-- A sequence is `Equal` to itself. -/
theorem order_reflexive (bytes : Array UInt8) (fuel : Nat)
    (hfit : bytes.size < 2 ^ 32) (hf : bytes.size < fuel) :
    order bytes bytes fuel = some .Equal := by
  have hsize : bytes.size.toUInt32.toNat = bytes.size := by
    simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfit]
  have h := order_at_stop bytes bytes bytes.size.toUInt32 fuel (by simp)
    (fun _ _ => rfl) (.inl (by simp)) (by rw [hsize]; exact hf)
  simpa using h

/-! ## Range guards -/

theorem toUInt32_toNat_of_lt (n : Nat) (h : n < 2 ^ 32) :
    n.toUInt32.toNat = n := by
  show (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- The core range predicate is exactly a nonwrapping natural-number range
check, for every `u32` length, offset, and width: it never wraps. The sum
here is in `Nat`, not wrapping `UInt32` arithmetic. -/
theorem index_range_fits_success_iff (length offset width : UInt32) (fuel : Nat) :
    range_fits_impl length offset width fuel = some true ↔
      offset.toNat + width.toNat ≤ length.toNat := by
  by_cases hoff : offset > length
  · have hnat : length.toNat < offset.toNat := UInt32.lt_iff_toNat_lt.mp hoff
    simp [range_fits_impl, hoff]
    omega
  · have hle : offset ≤ length := by
      change ¬ length < offset at hoff
      rw [UInt32.lt_iff_toNat_lt] at hoff
      rw [UInt32.le_iff_toNat_le]
      omega
    have hsub : (length - offset).toNat = length.toNat - offset.toNat :=
      UInt32.toNat_sub_of_le _ _ hle
    simp only [range_fits_impl, hoff, decide_false, Bool.false_eq_true, ↓reduceIte,
      pure, Option.some.injEq, decide_eq_true_eq]
    rw [UInt32.le_iff_toNat_le, hsub]
    have : offset.toNat ≤ length.toNat := UInt32.le_iff_toNat_le.mp hle
    omega

/-- The predicate is total: it answers for every input and every fuel. -/
theorem index_range_fits_total (length offset width : UInt32) (fuel : Nat) :
    ∃ fits, range_fits_impl length offset width fuel = some fits := by
  simp [range_fits_impl]

/-- The package spelling inherits the exact nonwrapping characterization. -/
theorem range_fits_success_iff (length offset width : UInt32) (fuel : Nat) :
    range_fits length offset width fuel = some true ↔
      offset.toNat + width.toNat ≤ length.toNat := by
  rw [range_fits_eq_index_range_fits]
  exact index_range_fits_success_iff length offset width fuel

/-! ## Binary pattern matching -/

theorem first_stop (p : Nat → Prop) (n : Nat) :
    ∃ k, k ≤ n ∧ (∀ j < k, p j) ∧ (k = n ∨ ¬p k) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega, .inl rfl⟩
  | succ n ih =>
    obtain ⟨k, le, pre, stop⟩ := ih
    rcases stop with rfl | bad
    · by_cases atEnd : p k
      · exact ⟨k+1, by omega, fun j hj => by
          by_cases h : j = k
          · simpa [h] using atEnd
          · exact pre j (by omega), .inl rfl⟩
      · exact ⟨k, by omega, pre, .inr atEnd⟩
    · exact ⟨k, by omega, pre, .inr bad⟩

/-- Exact array equality for every representable pair of byte views. -/
theorem equal_spec (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : a.size < fuel) :
    equal a b fuel = some (decide (a = b)) := by
  have aw := toUInt32_toNat_of_lt _ ha
  have bw := toUInt32_toNat_of_lt _ hb
  by_cases size : a.size = b.size
  · obtain ⟨k, le, pre, stop⟩ :=
      first_stop (fun j => a.getD j 0 = b.getD j 0) a.size
    have kw := toUInt32_toNat_of_lt k (by omega)
    have result := equal_at_stop a b k.toUInt32 fuel (by rw [size])
      (by rw [UInt32.le_iff_toNat_le, kw, aw]; omega)
      (fun j hj => pre j.toNat (by change j.toNat < k.toUInt32.toNat at hj; omega))
      (by rcases stop with h | h
          · exact .inl (by rw [h])
          · exact .inr (by simpa [kw] using h))
      (by omega)
    by_cases endOfView : k = a.size
    · have same : a = b := Array.ext size fun j ja jb => by
        simpa [Array.getD_eq_getD_getElem?, ja, jb] using pre j (by omega)
      simpa [endOfView, same] using result
    · have diff : a ≠ b := by
        intro h
        exact (stop.resolve_left endOfView) (by rw [h])
      have kn : k.toUInt32 ≠ a.size.toUInt32 := fun h => endOfView (by
        simpa [kw, aw] using congrArg UInt32.toNat h)
      rw [beq_eq_false_iff_ne.mpr kn] at result
      simpa [diff] using result
  · have unequal : a ≠ b := fun h => size (congrArg Array.size h)
    have width : a.size.toUInt32 ≠ b.size.toUInt32 := fun h => size (by
      simpa [aw, bw] using congrArg UInt32.toNat h)
    simpa [unequal] using equal_length_mismatch a b fuel width

/-- The fit check and the slice are relative to the supplied view. Bounds
are expressed in natural numbers so the statement also covers u32 wraparound. -/
theorem match_at_spec (src needle : Array UInt8) (off : UInt32) (fuel : Nat)
    (hs : src.size < 2^32) (hn : needle.size < 2^32) (hf : needle.size < fuel) :
    match_at src needle off fuel = some (decide
      (off.toNat + needle.size ≤ src.size ∧
        src.extract off.toNat (off.toNat + needle.size) = needle)) := by
  have sw := toUInt32_toNat_of_lt _ hs
  have nw := toUInt32_toNat_of_lt _ hn
  have guard := range_fits_success_iff src.size.toUInt32 off needle.size.toUInt32 fuel
  rw [sw, nw] at guard
  by_cases fits : off.toNat + needle.size ≤ src.size
  · have size : (src.extract off.toNat (off.toNat + needle.size)).size = needle.size := by
      simp [Array.size_extract, Nat.min_eq_left fits]
    simp [match_at, guard.mpr fits, nw, fits]
    exact equal_spec _ needle fuel (by omega) hn (by omega)
  · obtain ⟨b, total⟩ := index_range_fits_total src.size.toUInt32 off needle.size.toUInt32 fuel
    rw [← range_fits_eq_index_range_fits] at total
    cases b with
    | false => simp [match_at, total, fits]
    | true => exact (fits (guard.mp total)).elim

theorem has_prefix_spec (src prefix_ : Array UInt8) (fuel : Nat)
    (hs : src.size < 2^32) (hp : prefix_.size < 2^32) (hf : prefix_.size < fuel) :
    has_prefix src prefix_ fuel = some (decide
      (prefix_.size ≤ src.size ∧ src.extract 0 prefix_.size = prefix_)) := by
  simp [has_prefix, match_at_spec src prefix_ 0 fuel hs hp hf]

theorem has_suffix_spec (src suffix : Array UInt8) (fuel : Nat)
    (hs : src.size < 2^32) (hp : suffix.size < 2^32) (hf : suffix.size < fuel) :
    has_suffix src suffix fuel = some (decide
      (suffix.size ≤ src.size ∧ src.extract (src.size - suffix.size) src.size = suffix)) := by
  have sw := toUInt32_toNat_of_lt _ hs
  have pw := toUInt32_toNat_of_lt _ hp
  have le : suffix.size.toUInt32 ≤ src.size.toUInt32 ↔ suffix.size ≤ src.size := by
    rw [UInt32.le_iff_toNat_le, sw, pw]
  by_cases fits : suffix.size ≤ src.size
  · have sub := UInt32.toNat_sub_of_le _ _ (le.mpr fits)
    rw [sw, pw] at sub
    have frame : (src.extract (src.size - suffix.size) src.size).size = suffix.size := by
      simp [Array.size_extract]; omega
    simp [has_suffix, le.mpr fits, sub, pw, Nat.sub_add_cancel fits, fits]
    exact equal_spec _ suffix fuel (by omega) hp (by omega)
  · have neg : decide (suffix.size.toUInt32 ≤ src.size.toUInt32) = false :=
      decide_eq_false (fun h => fits (le.mp h))
    simp only [has_suffix, neg, Bool.false_eq_true, ↓reduceIte, fits, false_and, decide_false]
    rfl

/-! ## Successful copies and destination frames

Array lengths must fit the Oak `u32` length domain. The fit hypotheses are
natural-number forms of the extracted successful guards, so they also exclude
wrapping destination indices. Each loop needs one fuel step per copied byte
and one final guard step, including for an empty source.
-/

/-- The remaining suffix of the offset-copy loop writes only its own interval. -/
private theorem copy_at_loop_spec (src : Array UInt8) (offset : UInt32)
    (hsrc : src.size < 2 ^ 32) (fuel : Nat) :
    ∀ (dst : Array UInt8) (i : UInt32),
      offset.toNat + src.size ≤ dst.size → dst.size < 2 ^ 32 →
      i.toNat ≤ src.size → src.size - i.toNat < fuel →
      ∃ dst' i', copy_at.loop1 dst offset src src.size.toUInt32 i fuel =
          some (dst', i') ∧
        dst'.size = dst.size ∧
        ∀ k, dst'.getD k 0 =
          if offset.toNat + i.toNat ≤ k ∧ k < offset.toNat + src.size
          then src.getD (k - offset.toNat) 0 else dst.getD k 0 := by
  induction fuel with
  | zero => intro dst i _ _ _ hf; omega
  | succ fuel ih =>
    intro dst i hfit hsmall hi hf
    unfold copy_at.loop1
    have hsz : src.size.toUInt32.toNat = src.size := toUInt32_toNat_of_lt _ hsrc
    by_cases hlt : i.toNat < src.size
    · have hc : decide (i < src.size.toUInt32) = true := by
        apply decide_eq_true
        rw [UInt32.lt_iff_toNat_lt, hsz]
        exact hlt
      simp only [hc, ↓reduceIte]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hindex : (offset + i).toNat = offset.toNat + i.toNat := by
        rw [UInt32.toNat_add]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨dst', i', heq, hsize, hget⟩ :=
        ih (dst.setIfInBounds (offset + i).toNat (src.getD i.toNat 0)) (i + 1)
          (by simpa only [Array.size_setIfInBounds] using hfit)
          (by simpa only [Array.size_setIfInBounds] using hsmall)
          (by omega) (by omega)
      refine ⟨dst', i', heq, by simpa only [Array.size_setIfInBounds] using hsize, ?_⟩
      intro k
      rw [hget k]
      by_cases hk : offset.toNat + (i + 1).toNat ≤ k ∧ k < offset.toNat + src.size
      · rw [if_pos hk, if_pos ⟨by omega, hk.2⟩]
      · rw [if_neg hk, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hindex]
        by_cases hki : offset.toNat + i.toNat = k
        · rw [if_pos hki, if_pos (by omega), Option.getD_some,
            if_pos ⟨by omega, by omega⟩, show k - offset.toNat = i.toNat by omega]
        · rw [if_neg hki, ← Array.getD_eq_getD_getElem?, if_neg (by omega)]
    · have hc : decide (i < src.size.toUInt32) = false := by
        apply decide_eq_false
        rw [UInt32.lt_iff_toNat_lt, hsz]
        exact hlt
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨dst, i, rfl, rfl, ?_⟩
      intro k
      rw [if_neg (by omega)]

/-- Every successful in-domain offset copy returns the source length, writes
exactly the source at `offset`, and preserves the full destination frame.
`src.size < fuel` is exactly at least `src.size + 1` loop steps. -/
theorem copy_at_spec (dst src : Array UInt8) (offset : UInt32) (fuel : Nat)
    (hsmall : dst.size < 2 ^ 32)
    (hfit : offset.toNat + src.size ≤ dst.size) (hf : src.size < fuel) :
    ∃ dst', copy_at dst offset src fuel = some (.Ok src.size.toUInt32, dst') ∧
      dst'.size = dst.size ∧
      ∀ k, dst'.getD k 0 =
        if offset.toNat ≤ k ∧ k < offset.toNat + src.size
        then src.getD (k - offset.toNat) 0 else dst.getD k 0 := by
  have hsrc : src.size < 2 ^ 32 := by omega
  have hdst : dst.size.toUInt32.toNat = dst.size := toUInt32_toNat_of_lt _ hsmall
  have hsz : src.size.toUInt32.toNat = src.size := toUInt32_toNat_of_lt _ hsrc
  have hguard : range_fits dst.size.toUInt32 offset src.size.toUInt32 fuel = some true := by
    rw [range_fits_success_iff, hdst, hsz]
    exact hfit
  obtain ⟨dst', i', heq, hsize, hget⟩ :=
    copy_at_loop_spec src offset hsrc fuel dst 0 hfit hsmall (by simp) (by simpa using hf)
  refine ⟨dst', ?_, hsize, ?_⟩
  · simp [copy_at, hguard, heq]
  · simpa using hget

/-- The extracted prefix-copy loop is the offset-copy loop at zero. This is
an equality of existing executable definitions, not a replacement model. -/
private theorem copy_into_loop_eq (dst src : Array UInt8) (n i : UInt32) (fuel : Nat) :
    copy_into.loop1 dst src n i fuel = copy_at.loop1 dst 0 src n i fuel := by
  induction fuel generalizing dst i with
  | zero => rfl
  | succ fuel ih =>
    simp only [copy_into.loop1, copy_at.loop1, UInt32.zero_add]
    split <;> simp_all

/-- A prefix copy writes every source byte and preserves every destination
byte beyond the source, along with the complete destination size. -/
theorem copy_into_spec (dst src : Array UInt8) (fuel : Nat)
    (hsmall : dst.size < 2 ^ 32) (hfit : src.size ≤ dst.size)
    (hf : src.size < fuel) :
    ∃ dst', copy_into dst src fuel = some (.Ok src.size.toUInt32, dst') ∧
      dst'.size = dst.size ∧
      ∀ k, dst'.getD k 0 = if k < src.size then src.getD k 0 else dst.getD k 0 := by
  have hsrc : src.size < 2 ^ 32 := by omega
  have hnotshort : ¬ dst.size.toUInt32 < src.size.toUInt32 := by
    rw [UInt32.lt_iff_toNat_lt, toUInt32_toNat_of_lt _ hsmall, toUInt32_toNat_of_lt _ hsrc]
    omega
  obtain ⟨dst', i', heq, hsize, hget⟩ :=
    copy_at_loop_spec src 0 hsrc fuel dst 0 (by simpa using hfit) hsmall
      (by simp) (by simpa using hf)
  refine ⟨dst', ?_, hsize, ?_⟩
  · simp [copy_into, hnotshort, copy_into_loop_eq, heq]
  · simpa using hget


-- k is one past the rightmost match, or zero when it is absent. Skipping
-- a clear vector leaves the candidate prefix at least k bytes long.
private theorem skip_last_blocks (src : Array UInt8) (needle : UInt8) (k : Nat)
    (hit : k = 0 ∨ src.getD (k-1) 0 = needle)
    (fuel : Nat) (e : UInt32) (lo : k ≤ e.toNat) (enough : e.toNat < fuel) :
    ∃ p, find_last.loop1 src e (Simd.Bytes16.splat needle) fuel = some p ∧
      k ≤ p.toNat ∧ p.toNat ≤ e.toNat := by
  induction fuel generalizing e with
  | zero => omega
  | succ f ih =>
    rw [find_last.loop1]
    split
    · rename_i guard
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at guard
      have room : 16 ≤ e.toNat := UInt32.le_iff_toNat_le.mp guard.1
      have sub : (e-16).toNat = e.toNat - 16 := UInt32.toNat_sub_of_le _ _ guard.1
      have keep : k ≤ (e-16).toNat := by
        by_cases keep : k ≤ (e-16).toNat
        · exact keep
        exfalso
        rcases hit with zero | matchByte
        · omega
        · have offset : k - 1 - (e-16).toNat < 16 := by omega
          have ne := no_lane _ _ _ guard.2 _ offset
          have idx : (e-16).toNat + (k-1-(e-16).toNat) = k-1 := by omega
          rw [idx] at ne
          exact ne matchByte
      obtain ⟨p, run, lower, upper⟩ := ih (e-16) keep (by omega)
      exact ⟨p, run, lower, by omega⟩
    · exact ⟨e, rfl, lo, Nat.le_refl _⟩

private theorem finish_last (src : Array UInt8) (needle : UInt8) (k : Nat)
    (hit : k = 0 ∨ src.getD (k-1) 0 = needle)
    (suffix : ∀ j, k ≤ j → j < src.size → src.getD j 0 ≠ needle)
    (fuel : Nat) (e : UInt32) (lo : k ≤ e.toNat) (hi : e.toNat ≤ src.size)
    (enough : e.toNat < fuel) :
    find_last.loop2 src needle e fuel = some k.toUInt32 := by
  induction fuel generalizing e with
  | zero => omega
  | succ f ih =>
    rw [find_last.loop2]
    by_cases eq : k = e.toNat
    · subst k
      rcases hit with zero | matchByte
      · have he : e = 0 := UInt32.toNat_inj.mp zero
        simp [he]
      · by_cases h : e = 0
        · simp [h]
        · have pos : 0 < e.toNat := Nat.pos_of_ne_zero (fun hz => h (UInt32.toNat_inj.mp hz))
          have one : (1 : UInt32) ≤ e := UInt32.le_iff_toNat_le.mpr pos
          have sub : (e-1).toNat = e.toNat-1 := UInt32.toNat_sub_of_le _ _ one
          simp [Array.getD_eq_getD_getElem?] at matchByte
          simp [sub, matchByte]
    · have pos : 0 < e.toNat := by omega
      have one : (1 : UInt32) ≤ e := UInt32.le_iff_toNat_le.mpr pos
      have sub : (e-1).toNat = e.toNat-1 := UInt32.toNat_sub_of_le _ _ one
      have miss := suffix (e.toNat-1) (by omega) (by omega)
      have hp : (0 : UInt32) < e := UInt32.lt_iff_toNat_lt.mpr pos
      simp only [Array.getD_eq_getD_getElem?] at miss
      simp [hp, sub, miss]
      exact ih (e-1) (by omega) (by omega) (by omega)

/-- For every Oak-sized input, the vector and scalar loops return the
rightmost matching byte. A match-free input returns ordinary absence. -/
theorem find_last_at_stop (src : Array UInt8) (needle : UInt8) (k fuel : Nat)
    (fits : src.size < 2^32) (bound : k ≤ src.size)
    (hit : k = 0 ∨ src.getD (k-1) 0 = needle)
    (suffix : ∀ j, k ≤ j → j < src.size → src.getD j 0 ≠ needle)
    (enough : src.size < fuel) :
    find_last src needle fuel = some (if k = 0 then .None else .Some (k-1).toUInt32) := by
  have size := toUInt32_toNat_of_lt _ fits
  obtain ⟨p, run, lo, hi⟩ := skip_last_blocks src needle k hit fuel src.size.toUInt32
    (by omega) (by omega)
  have stop := finish_last src needle k hit suffix fuel p lo (by omega) (by omega)
  have small := toUInt32_toNat_of_lt k (by omega)
  cases k with
  | zero => simp [find_last, run, stop]
  | succ n =>
    have ne : (n+1).toUInt32 ≠ 0 := by intro h; simp [h] at small
    simp [find_last, run, stop]
    simpa using ne

end Oak.Stdlib.Bytes
