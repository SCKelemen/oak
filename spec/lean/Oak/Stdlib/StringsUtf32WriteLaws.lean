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
    utf8_to_utf32.loop3 dst src at_ out fuel =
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
      simp [utf8_to_utf32.loop3, off, dstEq, words, ←pos]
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
        rw [utf8_to_utf32.loop3]
        simp only [live, decide_true, if_true, utf8_validated_scalar_spec src at_ fuel sizeFits seq input, bind, Option.bind]
        simpa [words, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail

-- The maximum total byte length can be reached only if every individual
-- sequence reaches its four-byte maximum.
private theorem four_byte_bound (ps : List Piece) (decoded : ∀ p ∈ ps, Seq p.1 p.2) :
    (ps.flatMap Prod.fst).length ≤ 4 * ps.length ∧
    ((ps.flatMap Prod.fst).length = 4 * ps.length → ∀ p ∈ ps, p.1.length = 4) := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    have head := (Oak.Utf8Validity.seq_length_bounds (decoded p (by simp))).2
    have tail := ih (fun q h => decoded q (by simp [h]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.forall_mem_cons]
    exact ⟨by omega, fun eq => ⟨by omega, tail.2 (by omega)⟩⟩

-- A four-byte lead selects precisely the payload operation used by the
-- fixed-stride loop. The existing scalar theorem supplies its decoded value.
private theorem read_four (src : Array UInt8) (at_ : UInt32) (fuel : Nat) (sizeFits : src.size < 2^32)
    {bs rest : List Nat} {u : Nat} (seq : Seq bs u) (width : bs.length = 4)
    (input : (src.toList.map UInt8.toNat).drop at_.toNat = bs ++ rest) :
    utf8_value4 (src.getD at_.toNat 0).toUInt32 (src.getD (at_+1).toNat 0).toUInt32
      (src.getD (at_+2).toNat 0).toUInt32 (src.getD (at_+3).toNat 0).toUInt32 fuel = some u.toUInt32 := by
  have decoded := utf8_validated_scalar_spec src at_ fuel sizeFits seq input
  have lead : ∃ a tail, bs = a::tail ∧ 240 ≤ a := by cases seq <;> simp_all <;> omega
  obtain ⟨a,tail,rfl,high⟩ := lead
  have extent := congrArg List.length input
  simp only [List.length_drop, List.length_map, Array.length_toList, List.length_append, List.length_cons] at extent
  have inside : at_.toNat < src.size := by omega
  have first := congrArg (fun xs => xs[0]?) input
  simp [List.getElem?_drop, inside] at first
  have ge : 240 ≤ (src.getD at_.toNat 0).toUInt32.toNat := by simpa [Array.getD, inside, first] using high
  simp (disch := omega) only [utf8_validated_scalar, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat,
    decide_eq_true_eq, if_neg, utf8_value4, bind, pure, Pure.pure, Option.bind, Option.some.injEq,
    TextScalar.mk.injEq] at decoded
  exact congrArg some decoded.1

private theorem four_loop_agrees (src : Array UInt8) (sizeFits : src.size < 2^32) (needed : UInt32)
    (size : src.size = 4 * needed.toNat) (ps : List Piece) (decoded : ∀ p ∈ ps, Seq p.1 p.2)
    (wide : ∀ p ∈ ps, p.1.length = 4) (dst : Array UInt32) (out : UInt32) (fuel : Nat)
    (remaining : out.toNat + ps.length = needed.toNat)
    (input : (src.toList.map UInt8.toNat).drop (4*out.toNat) = ps.flatMap Prod.fst) :
    utf8_to_utf32.loop2 dst src needed out fuel =
      (utf8_to_utf32.loop3 dst src (out*4) out fuel).map (fun (a,_,i) => (a,i)) := by
  have sn : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction ps generalizing dst out fuel with
  | nil =>
    have done_ : out = needed := UInt32.toNat_inj.mp (by simpa using remaining)
    have end_ : out*4 = src.size.toUInt32 := UInt32.toNat_inj.mp (by
      rw [UInt32.toNat_mul, sn]; change out.toNat*4 % 2^32 = src.size
      rw [Nat.mod_eq_of_lt (by rw [done_]; omega)]; rw [done_]; omega)
    subst out
    cases fuel <;> simp [utf8_to_utf32.loop2, utf8_to_utf32.loop3, end_]
  | cons p ps ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have width := wide p (by simp)
      have seq := decoded p (by simp)
      simp only [List.length_cons] at remaining
      have live : out < needed := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have atNat : (out*4).toNat = 4*out.toNat := by
        rw [UInt32.toNat_mul]; change out.toNat*4 % 2^32 = 4*out.toNat
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have before : out*4 < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have next : (out+1).toNat = out.toNat+1 := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change out.toNat+1 < 2^32; omega)]; rfl
      simp only [List.flatMap_cons] at input
      have read_ := utf8_validated_scalar_spec src (out*4) fuel sizeFits seq (by simpa [atNat] using input)
      have four := read_four src (out*4) fuel sizeFits seq width (by simpa [atNat] using input)
      have tailInput : (src.toList.map UInt8.toNat).drop (4*(out+1).toNat) = ps.flatMap Prod.fst := by
        rw [next, show 4*(out.toNat+1) = 4*out.toNat + p.1.length by omega, ←List.drop_drop, input]; simp
      have advance : ((out*4).toNat+p.1.length).toUInt32 = (out+1)*4 := by
        apply UInt32.toNat_inj.mp
        rw [atNat, width, UInt32.toNat_mul, next]
        change (4*out.toNat+4) % 2^32 = ((out.toNat+1)*4) % 2^32
        congr 1; omega
      rw [utf8_to_utf32.loop2, utf8_to_utf32.loop3]
      simp only [live, before, decide_true, if_true, four, read_, advance, bind, Option.bind]
      exact ih (fun q h => decoded q (by simp [h])) (fun q h => wide q (by simp [h])) _ _ _
        (by omega) tailInput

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
    by_cases four : pieces.length.toUInt32 = src.size.toUInt32 / 4
    · have sn : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
      have pn : pieces.length.toUInt32.toNat = pieces.length := Nat.mod_eq_of_lt (by omega)
      have div_ := congrArg UInt32.toNat four
      rw [UInt32.toNat_div, sn, pn] at div_
      change pieces.length = src.size / 4 at div_
      have sizeEq := congrArg List.length input
      simp only [List.length_map, Array.length_toList] at sizeEq
      have bound := four_byte_bound pieces decoded
      have size : src.size = 4*pieces.length := by omega
      have agree := four_loop_agrees src sizeFits pieces.length.toUInt32 (by rwa [pn]) pieces decoded
        (bound.2 (by omega)) dst 0 fuel (by simp [pn]) (by simpa using input)
      simp [loop_] at agree
      simp [utf8_to_utf32, sized, text_result_ok, text_result_value, fits, different, ←four, agree, words]
    · simp [utf8_to_utf32, sized, text_result_ok, text_result_value, fits, different, four, loop_, words]

end Oak.Stdlib.Strings
