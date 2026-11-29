import Oak.Stdlib.StringsValidatedScalarLaws

/-! # UTF-16 conversion after a validated UTF-8 size measurement -/

namespace Oak.Stdlib.Strings
open Oak.Utf8Validity (Seq Valid)
open Oak.SourcePosition (utf16Width utf16Units)
private abbrev Piece := List Nat × Nat

/-- UTF-16 encoding of one scalar, in code units. -/
def scalarUnits (u : Nat) : List UInt16 :=
  if u < 65536 then [u.toUInt16]
  else [((u-65536)/1024 + 0xD800).toUInt16, ((u-65536)%1024 + 0xDC00).toUInt16]

private def units (ps : List Piece) := ps.flatMap (fun p => scalarUnits p.2)

private theorem scalar_width (u : Nat) : (scalarUnits u).length = utf16Width u := by
  simp [scalarUnits, utf16Width]; split <;> split <;> simp_all <;> omega

private theorem units_length (ps : List Piece) : (units ps).length = utf16Units (ps.map Prod.snd) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [units, utf16Units, scalar_width] using congrArg (utf16Width p.2 + ·) ih

private theorem seq_bound {bs : List Nat} {u : Nat} (seq : Seq bs u) :
    utf16Width u ≤ bs.length ∧ (utf16Width u = bs.length → bs = [u] ∧ u ≤ 127) := by
  have canon := Oak.Utf8Validity.seq_length_canonical seq
  unfold Oak.SourcePosition.utf8Width at canon
  cases seq <;> simp only [List.length_cons, List.length_nil] at canon ⊢ <;>
    unfold utf16Width <;> (repeat' split at canon) <;> (repeat' split) <;> simp_all <;> omega

private theorem pieces_bound (ps : List Piece) (decoded : ∀ p ∈ ps, Seq p.1 p.2) :
    (units ps).length ≤ (ps.flatMap Prod.fst).length ∧
    ((units ps).length = (ps.flatMap Prod.fst).length →
      units ps = (ps.flatMap Prod.fst).map Nat.toUInt16 ∧ ∀ b ∈ ps.flatMap Prod.fst, b ≤ 127) := by
  induction ps with
  | nil => simp [units]
  | cons p ps ih =>
    have one := seq_bound (decoded p (by simp))
    have tail := ih (fun x hx => decoded x (by simp [hx]))
    simp only [units, List.flatMap_cons, List.length_append, scalar_width] at tail ⊢
    constructor
    · omega
    · intro eq
      obtain ⟨bytes,ascii⟩ := one.2 (by omega)
      obtain ⟨rest,low⟩ := tail.2 (by omega)
      rw [bytes, rest]
      simp only [scalarUnits, if_pos (show p.2 < 65536 by omega), List.singleton_append,
        List.map_cons, true_and, List.forall_mem_cons, ascii]
      trivial

private theorem pieces_valid (ps : List Piece) (decoded : ∀ p ∈ ps, Seq p.1 p.2) :
    Valid (ps.flatMap Prod.fst) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .app (decoded p (by simp)) (ih (fun x hx => decoded x (by simp [hx])))

/-- A valid view has as many UTF-16 units as UTF-8 bytes exactly when every byte is ASCII. -/
theorem utf16Size_eq_length_iff_ascii {bs : List Nat} (valid : Valid bs) :
    utf16Size bs = bs.length ↔ ∀ b ∈ bs, b ≤ 127 := by
  have witness : ∃ ps : List Piece, ps.flatMap Prod.fst = bs ∧ ∀ p ∈ ps, Seq p.1 p.2 := by
    induction valid with
    | nil => exact ⟨[], rfl, by simp⟩
    | @app head rest u seq _ ih =>
      obtain ⟨ps, rfl, decoded⟩ := ih
      exact ⟨(head,u)::ps, rfl, by simpa using And.intro seq decoded⟩
  obtain ⟨ps,rfl,decoded⟩ := witness
  constructor
  · intro eq
    rw [utf16Size_sequences ps decoded, ←units_length] at eq
    exact ((pieces_bound ps decoded).2 eq).2
  · intro ascii
    generalize h : List.flatMap Prod.fst ps = xs at *
    clear h valid decoded ps
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have small := ascii a (by simp)
      have tail := ih (fun b hb => ascii b (by simp [hb]))
      change xs.countP (fun b => decide (b < 128 ∨ 192 ≤ b)) + xs.countP (fun b => decide (240 ≤ b)) = xs.length at tail
      change (a::xs).countP _ + (a::xs).countP _ = (a::xs).length
      simp only [List.countP_cons, List.length_cons, if_pos (show a < 128 ∨ 192 ≤ a from Or.inl (by omega)),
        if_neg (show ¬240 ≤ a by omega), decide_eq_true_eq] at *
      omega

private theorem surrogates (u : Nat) (range_ : 65536 ≤ u ∧ u ≤ 0x10ffff) (fuel : Nat) :
    utf16_high_surrogate (u.toUInt32-65536) fuel = some (((u-65536)/1024+55296).toUInt16) ∧
    utf16_low_surrogate (u.toUInt32-65536) fuel = some (((u-65536)%1024+56320).toUInt16) := by
  have val : u.toUInt32.toNat = u := Nat.mod_eq_of_lt (by omega)
  have sub := UInt32.toNat_sub_of_le u.toUInt32 65536
    (UInt32.le_iff_toNat_le.mpr (by change 65536 ≤ u.toUInt32.toNat; omega))
  change (u.toUInt32 - 65536).toNat = u.toUInt32.toNat - 65536 at sub
  rw [val] at sub
  constructor <;> simp only [utf16_high_surrogate, utf16_low_surrogate, pure, Pure.pure, Option.some.injEq] <;>
    apply UInt16.toNat_inj.mp <;>
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_add, UInt32.toNat_shiftRight, UInt32.toNat_and, sub,
      Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat, UInt16.toNat_ofNat']
  · change ((55296 + (u-65536)/1024)%2^32)%65536 = ((u-65536)/1024+55296)%65536
    omega
  · change ((56320 + ((u-65536) &&& (2^10-1)))%2^32)%65536 = ((u-65536)%1024+56320)%65536
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega

/-- Within the reserved byte range, serializing one code unit writes exactly
its two bytes in the requested order and leaves the surrounding bytes intact. -/
theorem utf16_store_bytes_spec (dst : Array UInt8) (out : UInt32) (unit : UInt16)
    (big : Bool) (fuel : Nat) (before after : List UInt8) (old₀ old₁ : UInt8)
    (dstFits : dst.size < 2^32) (pos : out.toNat = before.length)
    (shape : dst.toList = before ++ [old₀,old₁] ++ after) :
    let hi := (unit.toNat / 256).toUInt8
    let lo := (unit.toNat % 256).toUInt8
    utf16_store_bytes dst out unit big fuel =
      some ((), (before ++ (if big then [hi,lo] else [lo,hi]) ++ after).toArray) := by
  have total := congrArg List.length shape
  simp only [Array.length_toList, List.length_append, List.length_cons, List.length_nil] at total
  have next : (out+1).toNat = before.length+1 := by
    rw [UInt32.toNat_add, pos, Nat.mod_eq_of_lt (by change before.length+1 < 2^32; omega)]; rfl
  have hi : (unit >>> 8).toUInt8 = (unit.toNat/256).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have lo : unit.toUInt8 = (unit.toNat%256).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp
  cases big <;> simp [utf16_store_bytes, hi, lo, ←Array.toList_inj, shape, pos, next,
    List.append_assoc, List.set_append_right]

private theorem store_one (dst : Array UInt16) (out : UInt32) (u fuel : Nat)
    (bound : u ≤ 0x10ffff) (dstFits : dst.size < 2^32) (before old after : List UInt16)
    (pos : out.toNat = before.length) (room : old.length = utf16Width u)
    (shape : dst.toList = before ++ old ++ after) :
    utf16_store_scalar dst out u.toUInt32 fuel =
      some ((scalarUnits u).length.toUInt32, (before ++ scalarUnits u ++ after).toArray) := by
  have val : u.toUInt32.toNat = u := Nat.mod_eq_of_lt (by omega)
  have total := congrArg List.length shape
  simp only [Array.length_toList, List.length_append] at total
  by_cases bmp : u < 65536
  · have small : u.toUInt32 < 65536 := UInt32.lt_iff_toNat_lt.mpr (by change u.toUInt32.toNat < 65536; omega)
    have size : old.length = 1 := by simp [utf16Width, show u ≤ 65535 by omega] at room; exact room
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp size
    simp [utf16_store_scalar, small, scalarUnits, bmp, ←Array.toList_inj, shape, pos,
      List.append_assoc, List.set_append_right]
  · have large : ¬u.toUInt32 < 65536 := by rw [UInt32.lt_iff_toNat_lt]; change ¬u.toUInt32.toNat < 65536; omega
    have size : old.length = 2 := by simp [utf16Width, show ¬u ≤ 65535 by omega] at room; exact room
    obtain _ | ⟨x, tail⟩ := old
    · contradiction
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show tail.length = 1 by simpa using size)
    simp only [List.length_cons, List.length_nil] at total
    have next : (out+1).toNat = before.length+1 := by
      rw [UInt32.toNat_add, pos, Nat.mod_eq_of_lt (by change before.length+1 < 2^32; omega)]; rfl
    obtain ⟨hi,lo⟩ := surrogates u ⟨by omega,bound⟩ fuel
    simp [utf16_store_scalar, large, hi, lo, scalarUnits, bmp, ←Array.toList_inj, shape, pos, next,
      List.append_assoc, List.set_append_right]

private theorem write_loop (src : Array UInt8) (sizeFits : src.size < 2^32) (ps : List Piece)
    (decoded : ∀ p ∈ ps, Seq p.1 p.2) (dst : Array UInt16) (at_ out : UInt32) (fuel : Nat)
    (fits : at_.toNat ≤ src.size) (input : (src.toList.map UInt8.toNat).drop at_.toNat = ps.flatMap Prod.fst)
    (before room after : List UInt16) (pos : out.toNat = before.length) (slots : room.length = (units ps).length)
    (shape : dst.toList = before ++ room ++ after) (dstFits : dst.size < 2^32) (enough : ps.length < fuel) :
    utf8_to_utf16.loop2 dst src at_ out fuel =
      some ((before ++ units ps ++ after).toArray, src.size.toUInt32, (before.length+(units ps).length).toUInt32) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction ps generalizing at_ out fuel dst before room with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have end_ := congrArg List.length input
      simp at end_
      have off : at_ = src.size.toUInt32 := UInt32.toNat_inj.mp (by omega)
      have empty_ : room = [] := List.length_eq_zero_iff.mp slots
      have dstEq : dst = (before++after).toArray := by simpa [empty_] using congrArg List.toArray shape
      simp [utf8_to_utf16.loop2, off, dstEq, units, ←pos]
  | cons p ps ih =>
    have seq := decoded p (by simp)
    have positive := (Oak.Utf8Validity.seq_length_bounds seq).1
    simp only [List.flatMap_cons] at input
    have extent := congrArg List.length input
    simp only [List.length_drop, List.length_map, Array.length_toList, List.length_append] at extent
    have live : at_ < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have advance : (at_.toNat+p.1.length).toUInt32.toNat = at_.toNat+p.1.length := Nat.mod_eq_of_lt (by omega)
    cases fuel with
    | zero => omega
    | succ fuel =>
      let us := scalarUnits p.2
      change room.length = (us ++ units ps).length at slots
      rw [List.length_append] at slots
      have space : us.length ≤ room.length := by omega
      have roomSize := congrArg List.length shape
      simp only [Array.length_toList, List.length_append] at roomSize
      have outNat : (out + us.length.toUInt32).toNat = before.length+us.length := by
        rw [UInt32.toNat_add, pos, show us.length.toUInt32.toNat = us.length from Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have tailInput : (src.toList.map UInt8.toNat).drop (at_.toNat+p.1.length).toUInt32.toNat = ps.flatMap Prod.fst := by
        rw [advance, ←List.drop_drop, input]; simp
      let spare := room.drop us.length
      have write := store_one dst out p.2 fuel (Oak.Utf8Validity.seq_yields_scalar seq).1 dstFits
        before (room.take us.length) (spare ++ after) pos (by rw [List.length_take, Nat.min_eq_left space]; exact scalar_width _)
        (by simpa [spare, List.append_assoc, ←List.append_assoc (room.take _) (room.drop _)] using shape)
      let nextDst := (before ++ us ++ (spare ++ after)).toArray
      have nextFits : nextDst.size < 2^32 := by simp [nextDst, spare]; omega
      have tail := ih (fun x hx => decoded x (by simp [hx])) nextDst _ (out+us.length.toUInt32) fuel (by omega) tailInput
        (before++us) spare (by simpa using outNat) (by simp [spare]; omega)
        (by simp [nextDst, List.append_assoc]) nextFits (by simpa using enough)
      rw [utf8_to_utf16.loop2]
      simp only [live, decide_true, if_true, utf8_validated_scalar_spec src at_ fuel sizeFits seq input,
        write, bind, Option.bind]
      simpa [units, us, nextDst, List.append_assoc, Nat.add_assoc] using tail

private theorem ascii_loop (src : Array UInt8) (sizeFits : src.size < 2^32) (bs : List UInt8)
    (dst : Array UInt16) (at_ : UInt32) (fuel : Nat)
    (fits : at_.toNat ≤ src.size) (input : src.toList.drop at_.toNat = bs)
    (before room after : List UInt16) (pos : at_.toNat = before.length) (slots : room.length = bs.length)
    (shape : dst.toList = before ++ room ++ after) (enough : bs.length < fuel) :
    utf8_to_utf16.loop1 dst src at_ fuel =
      some ((before ++ bs.map UInt8.toUInt16 ++ after).toArray, src.size.toUInt32) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have extent := congrArg List.length input
  simp only [List.length_drop, Array.length_toList] at extent
  induction bs generalizing at_ fuel dst before room with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have off : at_ = src.size.toUInt32 := UInt32.toNat_inj.mp (by simp at extent; omega)
      have empty_ : room = [] := List.length_eq_zero_iff.mp slots
      have dstEq : dst = (before++after).toArray := by simpa [empty_] using congrArg List.toArray shape
      simp [utf8_to_utf16.loop1, off, dstEq]
  | cons b bs ih =>
    simp only [List.length_cons] at extent slots enough
    have live : at_ < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have next : (at_+1).toNat = at_.toNat+1 := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change at_.toNat+1 < 2^32; omega)]; rfl
    rw [List.drop_eq_getElem_cons (by simp; omega)] at input
    obtain ⟨head,rest⟩ := List.cons.inj input
    have value : src.getD at_.toNat 0 = b := by simpa [Array.getD, show at_.toNat < src.size by omega] using head
    cases room with
    | nil => simp at slots
    | cons old spare =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        let nextDst := dst.setIfInBounds at_.toNat b.toUInt16
        have write : nextDst.toList = (before++[b.toUInt16]) ++ spare ++ after := by
          simp [nextDst, shape, pos, List.append_assoc, List.set_append_right]
        have tail := ih nextDst (at_+1) fuel (by omega) (next ▸ rest) (before++[b.toUInt16]) spare
          (by simp [next, pos]) (by simpa using slots) write (by omega) (by omega)
        rw [utf8_to_utf16.loop1]
        simpa [live, value, nextDst, List.append_assoc] using tail

/-- The public UTF-16 unit converter writes the Unicode encoding of every
decoded scalar and preserves the destination beyond the reported unit count. -/
theorem utf8_to_utf16_write_spec (src : Array UInt8) (dst : Array UInt16) (fuel : Nat)
    (sizeFits : src.size < 2^32) (dstFits : dst.size < 2^32) (enough : src.size+1 < fuel)
    (ps : List (List Nat × Nat)) (decoded : ∀ p ∈ ps, Seq p.1 p.2)
    (input : src.toList.map UInt8.toNat = ps.flatMap Prod.fst)
    (capacity : (ps.flatMap (fun p => scalarUnits p.2)).length ≤ dst.size) :
    let encoded := ps.flatMap (fun p => scalarUnits p.2)
    utf8_to_utf16 dst src fuel = some (.Ok encoded.length.toUInt32,
      (encoded ++ dst.toList.drop encoded.length).toArray) := by
  change (units ps).length ≤ dst.size at capacity
  change utf8_to_utf16 dst src fuel = some (.Ok (units ps).length.toUInt32,
    (units ps ++ dst.toList.drop (units ps).length).toArray)
  obtain ⟨len,sized,exactLen⟩ := (utf8_to_utf16_size_spec src fuel sizeFits enough).1 (input ▸ pieces_valid ps decoded)
  rw [input, utf16Size_sequences ps decoded, ←units_length] at exactLen
  have lenEq : len = (units ps).length.toUInt32 := by rw [←exactLen]; simp
  subst len
  have sn : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have dn : dst.size.toUInt32.toNat = dst.size := Nat.mod_eq_of_lt dstFits
  have fits : ¬dst.size.toUInt32 < (units ps).length.toUInt32 := by rw [UInt32.lt_iff_toNat_lt, exactLen,dn]; omega
  simp only [utf8_to_utf16, sized, text_result_ok, text_result_value, fits, Bool.not_true,
    Bool.false_eq_true, decide_false, if_false, bind, Option.bind, pure, Pure.pure]
  by_cases ascii : (units ps).length = src.size
  · have equal : (units ps).length.toUInt32 = src.size.toUInt32 := congrArg Nat.toUInt32 ascii
    have srcLength := congrArg List.length input
    simp only [List.length_map, Array.length_toList] at srcLength
    have chars := ((pieces_bound ps decoded).2 (ascii.trans srcLength)).1
    have widen : src.toList.map UInt8.toUInt16 = units ps := by
      rw [chars, ←input, List.map_map]
      apply List.map_congr_left
      intro b _
      apply UInt16.toNat_inj.mp
      simp [Function.comp_apply]
    have loop_ := ascii_loop src sizeFits src.toList dst 0 fuel (by simp) (by simp)
      [] (dst.toList.take (units ps).length) (dst.toList.drop (units ps).length) rfl
      (by simp [ascii, show src.size ≤ dst.size by omega]) (by simp) (by simp; omega)
    simp [equal, loop_, widen]
  · have different : (units ps).length.toUInt32 ≠ src.size.toUInt32 := fun e => ascii (by
      have := congrArg UInt32.toNat e; omega)
    have countBound (pieces : List Piece) (ok : ∀ p ∈ pieces, Seq p.1 p.2) :
        pieces.length ≤ (pieces.flatMap Prod.fst).length := by
      induction pieces with
      | nil => simp
      | cons p rest ih =>
        have positive := (Oak.Utf8Validity.seq_length_bounds (ok p (by simp))).1
        have tail := ih (fun q h => ok q (by simp [h]))
        simp only [List.length_cons, List.flatMap_cons, List.length_append]
        omega
    have count := countBound ps decoded
    have srcLength := congrArg List.length input
    simp only [List.length_map, Array.length_toList] at srcLength
    have loop_ := write_loop src sizeFits ps decoded dst 0 0 fuel (by simp) (by simpa using input)
      [] (dst.toList.take (units ps).length) (dst.toList.drop (units ps).length) rfl
      (by simp [capacity]) (by simp) dstFits (by omega)
    simp [different, loop_]

end Oak.Stdlib.Strings
