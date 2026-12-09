import Oak.Stdlib.ProtobufExtracted
import Oak.Stdlib.VarintLaws
import Std.Tactic.BVDecide

namespace Oak.Stdlib.Protobuf

private theorem cursor_step (origin cursor limit : UInt32)
    (h : origin ≤ cursor) (h' : cursor < limit) :
    origin < cursor + 1 ∧ cursor + 1 ≤ limit := by bv_decide

private theorem valid_loop_bounds (src : Array UInt8) (origin : UInt32)
    (fuel : Nat) (cursor width : UInt32) (bits : UInt64) (valid : Bool)
    (stop used : UInt32) (word : UInt64) (hstart : origin ≤ cursor)
    (hvalid : valid = true → origin < cursor ∧ cursor ≤ src.size.toUInt32)
    (h : protobuf__read_uword.loop1 src cursor width bits valid fuel =
      some (stop, used, word, true)) :
    origin < stop ∧ stop ≤ src.size.toUInt32 := by
  induction fuel generalizing cursor width bits valid with
  | zero => simp [protobuf__read_uword.loop1] at h
  | succ fuel ih =>
    rw [protobuf__read_uword.loop1] at h
    split at h
    · rename_i guard
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at guard
      have step := cursor_step origin cursor src.size.toUInt32 hstart guard.1.1
      exact ih _ _ _ _ (UInt32.le_of_lt step.1) (fun _ => step) h
    · simp at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact hvalid rfl

/-- A successfully decoded tag, varint or length prefix consumes at least one
byte and finishes within the input. This also holds for padded encodings. -/
theorem valid_word_bounds (src : Array UInt8) (offset : UInt32) (fuel : Nat)
    (word : protobuf__Word) (h : protobuf__read_uword src offset fuel = some word)
    (hv : word.valid = true) : offset < word.next ∧ word.next ≤ src.size.toUInt32 := by
  unfold protobuf__read_uword at h
  split at h
  · rename_i guard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
    cases h
    exact cursor_step offset offset _ (UInt32.le_refl _) guard.1
  · cases hloop : protobuf__read_uword.loop1 src offset 0 0 false fuel with
    | none => simp [hloop] at h
    | some out =>
      obtain ⟨stop, used, bits, valid⟩ := out
      simp [hloop] at h
      subst word
      simp only at hv
      subst valid
      exact valid_loop_bounds src offset fuel offset 0 0 false stop used bits
        (UInt32.le_refl _) (by simp) hloop

private theorem fixed_end_bounds (origin start limit width : UInt32)
    (hs : origin < start) (hl : start ≤ limit) (hw : width ≤ limit - start) :
    origin < start + width ∧ start + width ≤ limit := by bv_decide

private theorem bytes_end_bounds (origin start limit : UInt32) (width : UInt64)
    (hs : origin < start) (hl : start ≤ limit) (hw : width ≤ (limit - start).toUInt64) :
    origin < start + width.toUInt32 ∧ start + width.toUInt32 ≤ limit := by bv_decide

/-- Every field accepted by the wire reader advances the cursor, even an
empty length-delimited field. Thus zero is available to mark an absent field
and iterating the returned offsets terminates within the input. -/
theorem read_advances (src : Array UInt8) (offset : UInt32) (fuel : Nat)
    (field : protobuf__Field) (h : protobuf__read src offset fuel = some (.Ok field)) :
    offset < field.next ∧ field.next ≤ src.size.toUInt32 := by
  unfold protobuf__read at h
  cases ht : protobuf__read_uword src offset fuel with
  | none => simp [ht] at h
  | some tag =>
    cases hv : tag.valid with
    | false => simp [ht, hv, protobuf__valid_unumber] at h
    | true =>
      have bounds := valid_word_bounds src offset fuel tag ht hv
      simp [ht, hv, protobuf__valid_unumber] at h
      split at h
      · simp at h
      · split at h
        · -- A varint value consumes another word.
          cases hi : protobuf__read_uword src tag.next fuel with
          | none => simp [hi] at h
          | some item =>
            cases vi : item.valid with
            | false => simp [hi, vi] at h
            | true =>
              simp [hi, vi] at h
              subst field
              have b := valid_word_bounds src tag.next fuel item hi vi
              exact ⟨UInt32.lt_trans bounds.1 b.1, b.2⟩
        · split at h
          · -- The length prefix itself advances even for an empty payload.
            cases hi : protobuf__read_uword src tag.next fuel with
            | none => simp [hi] at h
            | some len =>
              cases vi : len.valid with
              | false => simp [hi, vi] at h
              | true =>
                simp [hi, vi] at h
                split at h
                · simp at h
                · rename_i fits
                  simp at h
                  subst field
                  have b := valid_word_bounds src tag.next fuel len hi vi
                  apply bytes_end_bounds offset len.next src.size.toUInt32 len.bits
                    (UInt32.lt_trans bounds.1 b.1) b.2
                  simpa using fits
          · split at h
            · -- Both fixed widths pass the same checked range guard.
              have hstart : ¬ tag.next > src.size.toUInt32 := by
                exact UInt32.not_lt.mpr bounds.2
              simp [bytes__range_ufits, bytes__range_ufits_uimpl, hstart] at h
              generalize (if tag.bits.toUInt32 &&& 7 = 1 then (8 : UInt32) else 4) = width at h
              split at h
              · rename_i fits
                cases h
                exact fixed_end_bounds offset tag.next src.size.toUInt32 width bounds.1 bounds.2 fits
              · cases h
            · simp at h

/-- Starting at a field boundary, skip only complete nonmatching records before
the first length-delimited field with the requested number. -/
inductive FirstBytes (src : Array UInt8) (number : UInt32) (found : protobuf__Field) :
    UInt32 → Prop where
  | hit {offset fuel} (read : protobuf__read src offset fuel = some (.Ok found))
      (hm : found.number = number ∧ found.wire = 2) : FirstBytes src number found offset
  | skip {offset fuel field} (read : protobuf__read src offset fuel = some (.Ok field))
      (mismatch : ¬ (field.number = number ∧ field.wire = 2))
      (rest : FirstBytes src number found field.next) : FirstBytes src number found offset

private theorem stopped_result (src : Array UInt8) (number at_ : UInt32)
    (result : Result_Option_protobuf__Field_protobuf__Error) (fuel : Nat)
    (stop : UInt32) (found : protobuf__Field) (scanning : Bool)
    (h : protobuf__next_ubytes.loop1 src number at_ result false fuel =
      some (stop, .Ok (.Some found), scanning)) : result = .Ok (.Some found) := by
  cases fuel <;> simp [protobuf__next_ubytes.loop1] at h
  exact h.2.1

private theorem loop_first (src : Array UInt8) (number : UInt32) (fuel : Nat)
    (offset stop : UInt32) (found : protobuf__Field) (scanning : Bool)
    (h : protobuf__next_ubytes.loop1 src number offset (.Ok .None) true fuel =
      some (stop, .Ok (.Some found), scanning)) : FirstBytes src number found offset := by
  induction fuel generalizing offset with
  | zero => simp [protobuf__next_ubytes.loop1] at h
  | succ fuel ih =>
    rw [protobuf__next_ubytes.loop1] at h
    split at h
    · cases hr : protobuf__read src offset fuel with
      | none => simp [hr] at h
      | some res =>
        cases res with
        | Err e =>
          simp [hr] at h
          cases stopped_result _ _ _ _ _ _ _ _ h
        | Ok field =>
          by_cases hm : field.number = number ∧ field.wire = 2
          · simp [hr, hm.1, hm.2] at h
            have eq := stopped_result _ _ _ _ _ _ _ _ h
            cases eq
            exact .hit hr hm
          · simp [hr, hm] at h
            exact .skip hr hm (ih _ h)
    · simp at h

/-- A returned window is the first match from the supplied cursor. -/
theorem next_bytes_first (src : Array UInt8) (offset number : UInt32) (fuel : Nat)
    (field : protobuf__Field)
    (h : protobuf__next_ubytes src offset number fuel = some (.Ok (.Some field))) :
    FirstBytes src number field offset := by
  simp [protobuf__next_ubytes, protobuf__valid_unumber] at h
  split at h
  · cases h
  · cases hl : protobuf__next_ubytes.loop1 src number offset (.Ok .None) true fuel with
    | none => simp [hl] at h
    | some out =>
      obtain ⟨stop, result, scanning⟩ := out
      simp [hl] at h
      subst result
      exact loop_first _ _ _ _ _ _ _ hl

/-- Resuming at a returned cursor always advances, including empty elements. -/
theorem next_bytes_advances (src : Array UInt8) (offset number : UInt32) (fuel : Nat)
    (field : protobuf__Field)
    (h : protobuf__next_ubytes src offset number fuel = some (.Ok (.Some field))) :
    offset < field.next ∧ field.next ≤ src.size.toUInt32 := by
  have first := next_bytes_first _ _ _ _ _ h
  clear h
  induction first with
  | hit hr _ => exact read_advances _ _ _ _ hr
  | skip hr _ _ ih => exact ⟨UInt32.lt_trans (read_advances _ _ _ _ hr).1 ih.1, ih.2⟩

/-- Open enums use int32. At any offset, their field writer has the same
result and buffer as a varint writer given the sign-extended wire word. -/
theorem int32_writer_sign_extends (dst : Array UInt8) (offset field : UInt32)
    (v : Int32) (fuel : Nat) :
    protobuf__put_uint32 dst offset field v fuel =
      protobuf__put_uuint dst offset field v.toInt64.toUInt64 fuel := by
  unfold protobuf__put_uint32 protobuf__put_uint64
  cases protobuf__put_uuint dst offset field v.toInt64.toUInt64 fuel <;> rfl

-- The package loader qualifies the varint callee in the Protobuf extraction.
-- Relate it to the standalone extraction to reuse its byte-count theorem.
private theorem imported_size_loop (fuel : Nat) (n : UInt32) (rest : UInt64) :
    varint__varint_usize.loop1 n rest fuel = Varint.varint_size.loop1 n rest fuel := by
  induction fuel generalizing n rest with
  | zero => rfl
  | succ fuel ih =>
    simp only [varint__varint_usize.loop1, Varint.varint_size.loop1, ih]

/-- All negative enum numbers, declared or unknown, need exactly ten payload bytes. -/
theorem negative_enum_payload_size (v : Int32) (hv : v < 0) (fuel : Nat) (hf : 10 ≤ fuel) :
    varint__varint_usize v.toInt64.toUInt64 fuel = some 10 := by
  let word := v.toInt64.toUInt64
  have high : (0x8000000000000000 : UInt64) ≤ word := by dsimp [word]; bv_decide
  have lower := UInt64.le_iff_toNat_le.mp high
  change 9223372036854775808 ≤ word.toNat at lower
  have long : 9 < Varint.nbytes word.toNat := by
    apply (Varint.div_pow_ne_zero_iff _ 9 (by decide)).mp
    rw [Varint.pow128_9]
    omega
  have upper := Varint.nbytes_le_ten _ (UInt64.toNat_lt word)
  have size : Varint.nbytes word.toNat = 10 := by omega
  have hs := Varint.varint_size_spec word fuel (by omega)
  simpa [Varint.varint_size, varint__varint_usize, imported_size_loop, word, size] using hs

end Oak.Stdlib.Protobuf
