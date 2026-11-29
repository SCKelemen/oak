import Oak.Stdlib.StringsValidatedScalarLaws

/-! # Complete UTF-8 to UTF-32 conversion, including destination contents -/

namespace Oak.Stdlib.Strings
open Oak.Utf8Validity (Seq Valid)
open Oak.Stdlib.Utf8 (scalarStarts)

private abbrev Piece := List Nat × Nat
private def words (pieces : List Piece) := pieces.map (fun p => p.2.toUInt32)

private theorem size_of_pieces (pieces : List Piece) (decoded : ∀ p ∈ pieces, Seq p.1 p.2) :
    Valid (pieces.flatMap Prod.fst) ∧ scalarStarts (pieces.flatMap Prod.fst) = pieces.length := by
  induction pieces with
  | nil => exact ⟨.nil,rfl⟩
  | cons p rest ih =>
    have seq := decoded p (by simp)
    have tail := ih (fun x hx => decoded x (by simp [hx]))
    refine ⟨.app seq tail.1, ?_⟩
    have one := Utf8.scalarStarts_seq seq
    have endCount := tail.2
    unfold scalarStarts at one endCount ⊢
    simp only [List.flatMap_cons, List.countP_append, List.length_cons, one, endCount]
    omega


private theorem single_bytes (ps : List Piece) (ok : ∀ p ∈ ps, Seq p.1 p.2) :
    ps.length ≤ (ps.flatMap Prod.fst).length ∧ (ps.length = (ps.flatMap Prod.fst).length →
      words ps = (ps.flatMap Prod.fst).map Nat.toUInt32) := by
  induction ps with
  | nil => simp [words]
  | cons p ps ih =>
    have seq := ok p (by simp)
    have positive := (Oak.Utf8Validity.seq_length_bounds seq).1
    have tail := ih (fun q h => ok q (by simp [h]))
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    constructor
    · omega
    · intro eq
      have one : p.1.length = 1 := by omega
      have ascii {bs : List Nat} {u : Nat} (seq : Seq bs u) (len : bs.length = 1) : bs = [u] := by
        cases seq <;> simp_all
      have rest := tail.2 (by omega)
      change p.2.toUInt32 :: words ps = _
      rw [ascii seq one, rest]; rfl

private theorem write_loop (src : Array UInt8) (sizeFits : src.size < 2^32) (pieces : List Piece)
    (decoded : ∀ p ∈ pieces, Seq p.1 p.2) (dst : Array UInt32) (at_ out : UInt32) (fuel : Nat)
    (fits : at_.toNat ≤ src.size) (input : (src.toList.map UInt8.toNat).drop at_.toNat = pieces.flatMap Prod.fst)
    (before room after : List UInt32) (pos : out.toNat = before.length) (slots : room.length = pieces.length)
    (shape : dst.toList = before ++ room ++ after) (dstFits : dst.size < 2^32) (enough : pieces.length < fuel) :
    utf8_to_utf32.loop2 dst src at_ out fuel =
      some ((before ++ words pieces ++ after).toArray, src.size.toUInt32, (before.length+pieces.length).toUInt32) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction pieces generalizing at_ out fuel dst before room with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have end_ := congrArg List.length input
      simp at end_
      have off : at_ = src.size.toUInt32 := UInt32.toNat_inj.mp (by omega)
      have empty_ : room = [] := List.length_eq_zero_iff.mp slots
      have dstEq : dst = (before++after).toArray := by simpa [empty_] using congrArg List.toArray shape
      simp [utf8_to_utf32.loop2, off, dstEq, words, ←pos]
  | cons p rest ih =>
    have seq := decoded p (by simp)
    have positive := (Oak.Utf8Validity.seq_length_bounds seq).1
    simp only [List.flatMap_cons] at input
    have extent := congrArg List.length input
    simp only [List.length_drop, List.length_map, Array.length_toList, List.length_append] at extent
    have live : at_ < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have advance : (at_.toNat+p.1.length).toUInt32.toNat = at_.toNat+p.1.length := Nat.mod_eq_of_lt (by omega)
    cases room with
    | nil => simp at slots
    | cons old spare =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        have roomSize := congrArg List.length shape
        simp only [Array.length_toList, List.length_append, List.length_cons] at roomSize slots enough
        have outNat : (out+1).toNat = before.length+1 := by
          rw [UInt32.toNat_add, pos, Nat.mod_eq_of_lt (by change before.length+1 < 2^32; omega)]
          rfl
        have tailInput : (src.toList.map UInt8.toNat).drop (at_.toNat+p.1.length).toUInt32.toNat =
            rest.flatMap Prod.fst := by rw [advance, ←List.drop_drop, input]; simp
        have write : (dst.setIfInBounds out.toNat p.2.toUInt32).toList =
            (before++[p.2.toUInt32]) ++ spare ++ after := by
          simp [shape, pos, List.append_assoc, List.set_append_right]
        have tail := ih (fun x hx => decoded x (by simp [hx])) _ _ (out+1) fuel (by omega) tailInput
          (before++[p.2.toUInt32]) spare (by simpa using outNat) (by omega) write (by simpa using dstFits) (by omega)
        rw [utf8_to_utf32.loop2]
        simp only [live, decide_true, if_true, utf8_validated_scalar_spec src at_ fuel sizeFits seq input, bind, Option.bind]
        simpa [words, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail

/-- On a valid view and a sufficiently large destination the public converter
writes the decoded scalars in order and preserves every element after them. -/
theorem utf8_to_utf32_write_spec (src : Array UInt8) (dst : Array UInt32) (fuel : Nat)
    (sizeFits : src.size < 2^32) (dstFits : dst.size < 2^32) (enough : src.size+1 < fuel)
    (pieces : List (List Nat × Nat)) (decoded : ∀ p ∈ pieces, Seq p.1 p.2)
    (input : src.toList.map UInt8.toNat = pieces.flatMap Prod.fst) (capacity : pieces.length ≤ dst.size) :
    utf8_to_utf32 dst src fuel = some (.Ok pieces.length.toUInt32,
      ((pieces.map (fun p => p.2.toUInt32)) ++ dst.toList.drop pieces.length).toArray) := by
  obtain ⟨valid,count⟩ := size_of_pieces pieces decoded
  obtain ⟨len,sized,correct⟩ := (utf8_to_utf32_size_spec src fuel sizeFits enough).1 (input ▸ valid)
  rw [input,count] at correct
  have n : len = pieces.length.toUInt32 := by rw [←correct]; simp
  subst len
  have cap : pieces.length.toUInt32 ≤ dst.size.toUInt32 := UInt32.le_iff_toNat_le.mpr
    (by simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show pieces.length < 2^32 by omega), Nat.mod_eq_of_lt dstFits] using capacity)
  have bytes := Utf8.scalarStarts_le_length (src.toList.map UInt8.toNat)
  simp only [Array.length_toList, List.length_map] at bytes
  rw [input,count] at bytes
  have loop_ := write_loop src sizeFits pieces decoded dst 0 0 fuel (by simp) (by simpa using input)
    [] (dst.toList.take pieces.length) (dst.toList.drop pieces.length) rfl (by simp [capacity])
    (by simp) dstFits (by omega)
  have fits : ¬dst.size.toUInt32 < pieces.length.toUInt32 := by
    rw [UInt32.lt_iff_toNat_lt]
    exact Nat.not_lt.mpr (UInt32.le_iff_toNat_le.mp cap)
  by_cases ascii : pieces.length = src.size
  · have same := congrArg Nat.toUInt32 ascii
    have sizes := congrArg List.length input
    simp only [List.length_map, Array.length_toList] at sizes
    have chars := (single_bytes pieces decoded).2 (ascii.trans sizes)
    have widen : src.toList.map UInt8.toUInt32 = words pieces := by
      rw [chars, ←input, List.map_map]
      apply List.map_congr_left
      intro b _
      apply UInt32.toNat_inj.mp
      simp [Function.comp_apply]
    have fast := widen_loop_spec UInt8.toUInt32 utf8_to_utf32.loop1 (by intros; rw [utf8_to_utf32.loop1]; simp)
      src sizeFits src.toList dst 0 fuel (by simp) (by simp) [] (dst.toList.take pieces.length)
      (dst.toList.drop pieces.length) rfl (by simp [ascii, show src.size ≤ dst.size by omega]) (by simp) (by simp; omega)
    have room : ¬dst.size.toUInt32 < src.size.toUInt32 := same ▸ fits
    simp [utf8_to_utf32, sized, text_result_ok, text_result_value, room, same, fast, widen, words]
  · have different : pieces.length.toUInt32 ≠ src.size.toUInt32 := by
      intro h
      have := congrArg UInt32.toNat h
      simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show pieces.length < 2^32 by omega), Nat.mod_eq_of_lt sizeFits] at this
      contradiction
    simp [utf8_to_utf32, sized, text_result_ok, text_result_value, fits, different, loop_, words]

end Oak.Stdlib.Strings
