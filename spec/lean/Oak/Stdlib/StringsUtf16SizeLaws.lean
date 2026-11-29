import Oak.Stdlib.StringsUtf8Laws

/-! # UTF-16 sizing from validated UTF-8 byte views -/

namespace Oak.Stdlib.Strings
set_option maxRecDepth 65536
open Oak.Utf8Validity (Seq Valid)
open Oak.SourcePosition (utf16Width utf16Units)
open Oak.Stdlib.Utf8 (scalarStarts)

private def wideLeads (xs : List Nat) : Nat := xs.countP (fun b => 240 ≤ b)

/-- Every scalar contributes one code unit and each supplementary scalar
contributes one more. The model counts their starts in the UTF-8 input. -/
def utf16Size (xs : List Nat) : Nat := scalarStarts xs + wideLeads xs

private theorem seq_wide_leads {xs : List Nat} {u : Nat} (s : Seq xs u) :
    wideLeads xs = (if xs.length = 4 then 1 else 0) := by
  cases s <;> simp [wideLeads, List.countP_cons] <;> (repeat' split) <;> omega

private theorem seq_wide {xs : List Nat} {u : Nat} (s : Seq xs u) :
    1 + wideLeads xs = utf16Width u ∧ 1 + 3 * wideLeads xs ≤ xs.length := by
  have canonical := Oak.Utf8Validity.seq_length_canonical s
  have positive := (Oak.Utf8Validity.seq_length_bounds s).1
  unfold Oak.SourcePosition.utf8Width at canonical
  rw [seq_wide_leads s]
  unfold utf16Width
  (repeat' split at canonical) <;> (repeat' split) <;> omega

/-- The byte count agrees with the sum of the widths of the decoded scalars. -/
theorem utf16Size_sequences (pieces : List (List Nat × Nat))
    (decoded : ∀ p ∈ pieces, Seq p.1 p.2) :
    utf16Size (pieces.flatMap Prod.fst) = utf16Units (pieces.map Prod.snd) := by
  induction pieces with
  | nil => rfl
  | cons p rest ih =>
    have seq := decoded p (by simp)
    have tail := ih (fun x hx => decoded x (by simp [hx]))
    have h := (seq_wide seq).1
    have one := Utf8.scalarStarts_seq seq
    simp only [List.flatMap_cons, List.map_cons, utf16Units, utf16Size, scalarStarts, wideLeads, List.countP_append] at tail ⊢
    unfold wideLeads at h
    unfold scalarStarts at one
    omega

private theorem size_bound {xs : List Nat} (valid : Valid xs) :
    scalarStarts xs + 3 * wideLeads xs ≤ xs.length := by
  induction valid with
  | nil => decide
  | app seq _ ih =>
    have one := Utf8.scalarStarts_seq seq
    have h := (seq_wide seq).2
    unfold scalarStarts wideLeads at *
    simp only [List.countP_append, List.length_append]
    omega

private theorem size_upper {xs : List Nat} (valid : Valid xs) :
    xs.length ≤ 3 * scalarStarts xs + wideLeads xs ∧ wideLeads xs ≤ scalarStarts xs := by
  induction valid with
  | nil => decide
  | @app head rest u seq _ ih =>
    have one := Utf8.scalarStarts_seq seq
    have maxWidth := (Oak.Utf8Validity.seq_length_bounds seq).2
    have headBound : head.length ≤ 3 + wideLeads head ∧ wideLeads head ≤ 1 := by
      rw [seq_wide_leads seq]; split <;> omega
    unfold scalarStarts wideLeads at *
    simp only [List.length_append, List.countP_append]
    omega

private theorem seq_wide_fits {xs : List Nat} {u i : Nat} (s : Seq xs u)
    (hi : i < xs.length) (wide : 240 ≤ xs[i]) : i+4 ≤ xs.length := by
  cases s <;> simp only [List.length_cons, List.length_nil] at hi ⊢ <;>
    (rcases i with _ | _ | _ | _ | i) <;> first | omega | (simp at wide <;> omega)

private theorem wide_fits {xs : List Nat} (valid : Valid xs) (i : Nat)
    (hi : i < xs.length) (wide : 240 ≤ xs[i]) : i+4 ≤ xs.length := by
  induction valid generalizing i with
  | nil => simp at hi
  | @app head rest u seq _ ih =>
    by_cases left : i < head.length
    · rw [List.getElem_append_left left] at wide
      have := seq_wide_fits seq left wide
      simp; omega
    · rw [List.getElem_append_right (by omega)] at wide
      have := ih (i-head.length) (by simp at hi; omega) wide
      simp; omega

private theorem final_three {xs : List Nat} (valid : Valid xs) :
    wideLeads (xs.drop (xs.length-3)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro x mem
  obtain ⟨j, bound, eq⟩ := List.getElem_of_mem mem
  simp only [List.getElem_drop] at eq
  simp only [List.length_drop] at bound
  simp only [decide_eq_true_eq]
  intro wide
  rw [←eq] at wide
  have := wide_fits valid _ _ wide
  omega

private def textBytes (src : Array UInt8) := src.toList.map UInt8.toNat

private theorem wide_block (src : Array UInt8) (at_ : UInt32) (fits : at_.toNat + 16 ≤ src.size) :
    let block := Oak.Simd.Bytes16.load src at_
    let wide := Oak.Simd.Bytes16.subSat block (Oak.Simd.Bytes16.splat 112)
    Oak.Simd.popcount32 (Oak.Simd.Bytes16.mask wide) =
      (wideLeads (((textBytes src).drop at_.toNat).take 16)).toUInt32 := by
  let block := Oak.Simd.Bytes16.load src at_
  let adjust := fun b : UInt8 => if 112 ≤ b then b - 112 else 0
  have vector : Oak.Simd.Bytes16.subSat block (Oak.Simd.Bytes16.splat 112) = block.map adjust := by
    ext i hi
    simp [Oak.Simd.Bytes16.subSat, Oak.Simd.Bytes16.splat, adjust]
  have chunk : block.toList = (src.toList.drop at_.toNat).take 16 := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      simp [block, Oak.Simd.Bytes16.load, Array.getD, show at_.toNat+i < src.size by simp at hi; omega]
  have lane (b : UInt8) : (Oak.Simd.topBit 8 (adjust b).toNat == 1) = decide (240 ≤ b.toNat) := by
    have classify : ∀ i : Fin 256, (Oak.Simd.topBit 8 (adjust i.val.toUInt8).toNat == 1) =
        decide (240 ≤ i.val) := by decide +kernel
    simpa using classify ⟨b.toNat, b.toNat_lt⟩
  change Oak.Simd.popcount32 (Oak.Simd.Bytes16.mask (Oak.Simd.Bytes16.subSat block _)) = _
  rw [vector, Oak.Simd.popcount32_mask, Vector.toList_map, chunk]
  simp only [wideLeads, textBytes, ← List.map_drop, ← List.map_take, List.countP_map,
    Function.comp_def, lane]

private theorem wide_loop (src : Array UInt8) (sizeFits : src.size < 2^32)
    (total limit at_ : UInt32) (fuel : Nat) (bound : at_ ≤ limit) (fits : limit.toNat ≤ src.size)
    (ended : wideLeads ((textBytes src).drop limit.toNat) = 0) (enough : limit.toNat-at_.toNat < fuel) :
    utf8_to_utf16_size.loop2 src total limit at_ fuel =
      some (total + (wideLeads ((textBytes src).drop at_.toNat)).toUInt32, limit) := by
  induction fuel generalizing at_ total with
  | zero => omega
  | succ fuel ih =>
    rw [utf8_to_utf16_size.loop2]
    by_cases live : at_ < limit
    · have before := UInt32.lt_iff_toNat_lt.mp live
      have next : (at_+1).toNat = at_.toNat+1 := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change at_.toNat+1 < 2^32; omega)]
        rfl
      have head : (textBytes src).drop at_.toNat = (src.getD at_.toNat 0).toNat :: (textBytes src).drop (at_.toNat+1) := by
        rw [List.drop_eq_getElem_cons (by simp [textBytes]; omega)]
        simp [textBytes, Array.getD, show at_.toNat < src.size by omega]
      simp only [live, decide_true, if_true]
      rw [ih _ _ (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega), next, head]
      by_cases wide : 240 ≤ (src.getD at_.toNat 0).toNat
      · have w : 240 ≤ src.getD at_.toNat 0 := UInt8.le_iff_toNat_le.mpr wide
        simp only [wideLeads, List.countP_cons, w, wide, decide_true, if_true]
        rw [show (_ + 1 : Nat).toUInt32 = _ + (1 : UInt32) from UInt32.ofNat_add ..,
          UInt32.add_assoc, UInt32.add_comm 1]
      · have w : ¬240 ≤ src.getD at_.toNat 0 := by simpa [UInt8.le_iff_toNat_le] using wide
        simp only [wideLeads, List.countP_cons, w, wide, decide_false, Bool.false_eq_true, if_false, Nat.add_zero, UInt32.add_zero]
    · have eq : at_ = limit := UInt32.toNat_inj.mp (by rw [UInt32.lt_iff_toNat_lt] at live; rw [UInt32.le_iff_toNat_le] at bound; omega)
      subst at_
      simp [ended]

private theorem wide_blocks (src : Array UInt8) (sizeFits : src.size < 2^32)
    (total limit at_ : UInt32) (fuel tailFuel : Nat) (bound : at_ ≤ limit) (fits : limit.toNat ≤ src.size)
    (ended : wideLeads ((textBytes src).drop limit.toNat) = 0)
    (enough : limit.toNat-at_.toNat < fuel) (tailEnough : limit.toNat-at_.toNat < tailFuel) :
    ∃ t a, utf8_to_utf16_size.loop1 src total limit at_ fuel = some (t, a) ∧
      utf8_to_utf16_size.loop2 src t limit a tailFuel =
        some (total + (wideLeads ((textBytes src).drop at_.toNat)).toUInt32, limit) := by
  induction fuel generalizing total at_ with
  | zero => omega
  | succ fuel ih =>
    rw [utf8_to_utf16_size.loop1]
    by_cases live : 16 ≤ limit - at_
    · have remaining := UInt32.le_iff_toNat_le.mp live
      rw [UInt32.toNat_sub_of_le _ _ bound] at remaining
      change 16 ≤ limit.toNat - at_.toNat at remaining
      have next : (at_ + 16).toNat = at_.toNat + 16 := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change at_.toNat+16 < 2^32; omega)]
        rfl
      let xs := (textBytes src).drop at_.toNat
      have splitCount : wideLeads xs = wideLeads (xs.take 16) + wideLeads ((textBytes src).drop (at_.toNat+16)) := by
        conv => lhs; rw [←List.take_append_drop 16 xs]
        simp [wideLeads, xs, List.drop_drop]
      obtain ⟨t, a, blocks, tail⟩ := ih (total + (wideLeads (xs.take 16)).toUInt32) (at_ + 16)
        (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega) (by omega)
      refine ⟨t, a, ?_, ?_⟩
      · simp [live, wide_block src at_ (by omega), xs, blocks]
      · rw [tail, next]
        change _ = some (total + (wideLeads xs).toUInt32, limit)
        rw [splitCount, Nat.toUInt32, UInt32.ofNat_add, UInt32.add_assoc]
    · exact ⟨total, at_, by simp [live], wide_loop src sizeFits total limit at_ tailFuel bound fits ended tailEnough⟩

/-- The extracted sizer returns the exact mathematical UTF-16 unit count on
valid input, including at the largest representable byte lengths. -/
theorem utf8_to_utf16_size_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2^32)
    (enough : src.size+1 < fuel) :
    let xs := src.toList.map UInt8.toNat
    (Valid xs → ∃ n, utf8_to_utf16_size src fuel = some (.Ok n) ∧ n.toNat = utf16Size xs) ∧
    (¬Valid xs → utf8_to_utf16_size src fuel = some (.Err .InvalidEncoding)) := by
  let xs := textBytes src
  have length_ : xs.length = src.size := by simp [xs, textBytes]
  obtain ⟨good,bad⟩ := utf8_count_spec src fuel sizeFits enough
  constructor
  · intro valid
    have bound := size_bound (xs := xs) valid
    have countFits : (scalarStarts xs).toUInt32.toNat = scalarStarts xs := Nat.mod_eq_of_lt (by omega)
    have lenFits : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
    have diff := UInt32.toNat_sub_of_le src.size.toUInt32 (scalarStarts xs).toUInt32
      (UInt32.le_iff_toNat_le.mpr (by omega))
    let count := (scalarStarts xs).toUInt32
    have counted : utf8_count src fuel = some (.Ok count) := good valid
    refine ⟨(utf16Size xs).toUInt32, ?_, Nat.mod_eq_of_lt (by unfold utf16Size; omega)⟩
    simp only [utf8_to_utf16_size, counted, bind, Option.bind, pure, Pure.pure]
    by_cases scan : src.size.toUInt32 - count ≥ 3
    · have room := UInt32.le_iff_toNat_le.mp scan
      change 3 ≤ (src.size.toUInt32 - (scalarStarts xs).toUInt32).toNat at room
      by_cases four : count = src.size.toUInt32 / 4
      · have div_ := congrArg UInt32.toNat four
        rw [UInt32.toNat_div, lenFits] at div_
        change (scalarStarts xs).toUInt32.toNat = src.size / 4 at div_
        have upper := size_upper (xs := xs) valid
        have allWide : wideLeads xs = scalarStarts xs := by omega
        simp [scan, ←four, utf16Size, count, allWide, Nat.toUInt32, UInt32.ofNat_add]
      · have limit := UInt32.toNat_sub_of_le src.size.toUInt32 3
          (UInt32.le_iff_toNat_le.mpr (by change 3 ≤ src.size.toUInt32.toNat; omega))
        change (src.size.toUInt32-3).toNat = src.size.toUInt32.toNat-3 at limit
        have tail := final_three (xs := xs) valid
        obtain ⟨t, a, blocks, tailRun⟩ := wide_blocks src sizeFits count (src.size.toUInt32-3) 0 fuel fuel (by simp)
          (by omega) (by rw [limit, lenFits, ←length_]; exact tail)
          (by change (src.size.toUInt32-3).toNat-0 < fuel; omega)
          (by change (src.size.toUInt32-3).toNat-0 < fuel; omega)
        simp only [scan, four, beq_iff_eq, decide_true, if_true, blocks, tailRun, UInt32.toNat_zero, List.drop_zero]
        simp [utf16Size, count, xs, Nat.toUInt32, UInt32.ofNat_add]
    · have room : ¬3 ≤ (src.size.toUInt32 - (scalarStarts xs).toUInt32).toNat :=
        fun h => scan (UInt32.le_iff_toNat_le.mpr h)
      have none_ : wideLeads xs = 0 := by omega
      simp [scan, utf16Size, none_, count]
  · intro invalid
    simp [utf8_to_utf16_size, bad invalid]

/-- The byte API retains invalid encoding and reports overflow exactly when
twice the unit count would exceed the largest Oak view. -/
theorem utf8_to_utf16_bytes_size_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2^32)
    (enough : src.size+1 < fuel) :
    let xs := src.toList.map UInt8.toNat
    (Valid xs → utf8_to_utf16_bytes_size src fuel = some
      (if 2*utf16Size xs < 2^32 then .Ok (2*utf16Size xs).toUInt32 else .Err .SizeOverflow)) ∧
    (¬Valid xs → utf8_to_utf16_bytes_size src fuel = some (.Err .InvalidEncoding)) := by
  obtain ⟨good, bad⟩ := utf8_to_utf16_size_spec src fuel sizeFits enough
  constructor
  · intro valid
    obtain ⟨n, ran, exactSize⟩ := good valid
    simp only [utf8_to_utf16_bytes_size, ran, text_result_ok, text_result_value, bind, Option.bind,
      pure, Pure.pure, Bool.not_true, Bool.false_eq_true, if_false, ←exactSize]
    by_cases fits : 2*n.toNat < 2^32
    · have small : ¬n > 2147483647 := by rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]; change ¬2147483647 < n.toNat; omega
      rw [if_pos fits]
      simp [small, Nat.mul_comm 2, UInt32.ofNat_mul]
    · have large : n > 2147483647 := UInt32.lt_iff_toNat_lt.mpr (by change 2147483647 < n.toNat; omega)
      simp [fits, large]
  · intro invalid
    simp [utf8_to_utf16_bytes_size, bad invalid, text_result_ok]

end Oak.Stdlib.Strings
