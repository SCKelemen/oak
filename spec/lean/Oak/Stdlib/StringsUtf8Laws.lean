import Oak.Stdlib.BytesOrderLaws
import Oak.Stdlib.StringsExtracted
import Oak.Stdlib.Utf8ScanLaws

/-!
# Unicode semantics of the public strings scans

The strings extraction contains the UTF-8 dependency under its own
namespace. Induction on the extraction fuel equates its scan loops with
the leaf extraction. Only the result and error constructors change at the API.
-/

namespace Oak.Stdlib.Strings

open Oak.Utf8Validity (Valid)

private theorem ascii_block_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    utf8_pkg_ascii_block src a fuel = Utf8.utf8_pkg_ascii_block src a fuel := rfl

private theorem step_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    utf8_pkg_step src a fuel = Utf8.utf8_pkg_step src a fuel := rfl

private theorem ascii_blocks_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    utf8_pkg_ascii_end.loop1 src a fuel = Utf8.utf8_pkg_ascii_end.loop1 src a fuel := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    simp only [utf8_pkg_ascii_end.loop1, Utf8.utf8_pkg_ascii_end.loop1, ascii_block_bridge, ih]

private theorem ascii_tail_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    utf8_pkg_ascii_end.loop2 src a fuel = Utf8.utf8_pkg_ascii_end.loop2 src a fuel := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih => simp only [utf8_pkg_ascii_end.loop2, Utf8.utf8_pkg_ascii_end.loop2, ih]

private theorem ascii_end_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    utf8_pkg_ascii_end src a fuel = Utf8.utf8_pkg_ascii_end src a fuel := by
  simp only [utf8_pkg_ascii_end, Utf8.utf8_pkg_ascii_end, ascii_blocks_bridge, ascii_tail_bridge]

private theorem error_loop_bridge (src : Array UInt8) (a found : UInt32) (stop : Bool) (fuel : Nat) :
    utf8_pkg_scalar_error_at.loop1 src a found stop fuel =
      Utf8.utf8_pkg_scalar_error_at.loop1 src a found stop fuel := by
  induction fuel generalizing a found stop with
  | zero => rfl
  | succ fuel ih =>
    simp only [utf8_pkg_scalar_error_at.loop1, Utf8.utf8_pkg_scalar_error_at.loop1, step_bridge, ih]

private theorem locator_bridge (src : Array UInt8) (a : UInt32) (fuel : Nat) :
    utf8_pkg_first_error_at src a fuel = Utf8.utf8_pkg_first_error_at src a fuel := by
  simp only [utf8_pkg_first_error_at, Utf8.utf8_pkg_first_error_at, utf8_pkg_scalar_error_at,
    Utf8.utf8_pkg_scalar_error_at, ascii_end_bridge, error_loop_bridge]

private theorem count_loop_bridge (src : Array UInt8) (a total : UInt32) (ok : Bool) (fuel : Nat) :
    utf8_pkg_count.loop1 src a total ok fuel = Utf8.utf8_pkg_count.loop1 src a total ok fuel := by
  induction fuel generalizing a total ok with
  | zero => rfl
  | succ fuel ih =>
    simp only [utf8_pkg_count.loop1, Utf8.utf8_pkg_count.loop1, step_bridge, ascii_end_bridge, ih]

private def textCount : Utf8.Result_u32_Utf8Error → Result_u32_TextError
  | .Ok n => .Ok n
  | .Err _ => .Err .InvalidEncoding

private theorem count_bridge (src : Array UInt8) (fuel : Nat) :
    utf8_count src fuel = (Utf8.utf8_pkg_count src fuel).map textCount := by
  cases run : Utf8.utf8_pkg_count.loop1 src 0 0 true fuel with
  | none => simp [utf8_count, utf8_pkg_count, Utf8.utf8_pkg_count, count_loop_bridge, run]
  | some state =>
    obtain ⟨_, n, ok⟩ := state
    cases ok <;> simp [utf8_count, utf8_pkg_count, Utf8.utf8_pkg_count, count_loop_bridge, run, textCount]

theorem utf8_count_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : src.size + 1 < fuel) :
    let xs := src.toList.map UInt8.toNat
    (Valid xs → utf8_count src fuel = some (.Ok (Utf8.scalarStarts xs).toUInt32)) ∧
    (¬Valid xs → utf8_count src fuel = some (.Err .InvalidEncoding)) := by
  obtain ⟨valid, invalid⟩ := Utf8.count_spec src fuel sizeFits enough
  exact ⟨fun h => by simp [count_bridge, valid h, textCount],
         fun h => by simp [count_bridge, invalid h, textCount]⟩

/-- A valid input needs one UTF-32 unit per scalar. The result fits in
a word because the input length fits and every scalar uses at least one byte. -/
theorem utf8_to_utf32_size_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : src.size + 1 < fuel) :
    let xs := src.toList.map UInt8.toNat
    (Valid xs → ∃ n : UInt32, utf8_to_utf32_size src fuel = some (.Ok n) ∧
      n.toNat = Utf8.scalarStarts xs) ∧
    (¬Valid xs → utf8_to_utf32_size src fuel = some (.Err .InvalidEncoding)) := by
  obtain ⟨valid, invalid⟩ := utf8_count_spec src fuel sizeFits enough
  have bound := Utf8.scalarStarts_le_length (src.toList.map UInt8.toNat)
  simp only [List.length_map, Array.length_toList] at bound
  constructor
  · intro h
    exact ⟨(Utf8.scalarStarts (src.toList.map UInt8.toNat)).toUInt32,
      by simp [utf8_to_utf32_size, valid h], Nat.mod_eq_of_lt (by omega)⟩
  · intro h
    simp [utf8_to_utf32_size, invalid h]

theorem utf8_validate_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : src.size + 1 < fuel) :
    let xs := src.toList.map UInt8.toNat
    (Valid xs → utf8_validate src fuel = some true) ∧
    (¬Valid xs → utf8_validate src fuel = some false) := by
  obtain ⟨valid, invalid⟩ := utf8_count_spec src fuel sizeFits enough
  exact ⟨fun h => by simp [utf8_validate, valid h, text_result_ok],
         fun h => by simp [utf8_validate, invalid h, text_result_ok]⟩

theorem utf8_first_error_at_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2 ^ 32) (enough : src.size - start.toNat + 1 < fuel) :
    ∃ r, utf8_first_error_at src start fuel = some r ∧ Utf8.ErrorOffset src start.toNat r.toNat ∧
      (r = src.size.toUInt32 ↔ Valid ((src.toList.map UInt8.toNat).drop start.toNat)) := by
  obtain ⟨r, ran, offset, valid⟩ := Utf8.first_error_at_spec src start fuel sizeFits enough
  exact ⟨r, by simp [utf8_first_error_at, locator_bridge, ran], offset, valid⟩

theorem utf8_first_error_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : src.size + 1 < fuel) :
    ∃ r, utf8_first_error src fuel = some r ∧ Utf8.ErrorOffset src 0 r.toNat ∧
      (r = src.size.toUInt32 ↔ Valid (src.toList.map UInt8.toNat)) := by
  obtain ⟨r, ran, offset, valid⟩ := Utf8.first_error_spec src fuel sizeFits enough
  have bridge : utf8_pkg_first_error src fuel = Utf8.utf8_pkg_first_error src fuel := by
    simp only [utf8_pkg_first_error, Utf8.utf8_pkg_first_error, locator_bridge]
  exact ⟨r, by simp [utf8_first_error, bridge, ran], offset, valid⟩

/-- Removing redundant UTF-8 validation preserves the checked view result. -/
theorem typed_ends_agree (src pat : Array UInt8) (fuel : Nat)
    (hs : Oak.Utf8Exec.valid src = true) (hp : Oak.Utf8Exec.valid pat = true) :
    strings_has_prefix src pat fuel = text_has_prefix src pat fuel ∧
    strings_has_suffix src pat fuel = text_has_suffix src pat fuel := by
  simp [strings_has_prefix, strings_has_suffix, text_has_prefix, text_has_suffix, text_require, hs, hp]

private theorem prefix_bridge (a b : Array UInt8) (limit : UInt32) (fuel : Nat) :
    prefix_len a b limit fuel = Bytes.prefix_len a b limit fuel := by
  have blocks (n i : UInt32) (steps : Nat) : prefix_len.loop1 a b n i steps = Bytes.prefix_len.loop1 a b n i steps := by
    induction steps generalizing i with
    | zero => rfl
    | succ f ih => simp only [prefix_len.loop1, Bytes.prefix_len.loop1, block_equal, Bytes.block_equal, ih]
  have tailBytes (n i : UInt32) (steps : Nat) : prefix_len.loop2 a b n i steps = Bytes.prefix_len.loop2 a b n i steps := by
    induction steps generalizing i with
    | zero => rfl
    | succ f ih => simp only [prefix_len.loop2, Bytes.prefix_len.loop2, ih]
  simp only [prefix_len, Bytes.prefix_len, blocks, tailBytes]

private theorem equal_bridge (a b : Array UInt8) (fuel : Nat) :
    equal a b fuel = Bytes.equal a b fuel := by
  simp only [equal, Bytes.equal, prefix_bridge]

/-- All three projections preserve the byte predicates, including their fuel
bounds and the empty-pattern result at a byte offset inside a scalar. -/
theorem typed_patterns_agree (src pat : Array UInt8) (off : UInt32) (fuel : Nat) :
    strings_has_prefix src pat fuel = Bytes.has_prefix src pat fuel ∧
    strings_has_suffix src pat fuel = Bytes.has_suffix src pat fuel ∧
    strings_match_at src pat off fuel = Bytes.match_at src pat off fuel := by
  have atByte (i : UInt32) : match_at src pat i fuel = Bytes.match_at src pat i fuel := by
    simp only [match_at, Bytes.match_at, range_fits, Bytes.range_fits,
      index_range_fits, Bytes.index_range_fits, equal_bridge]
  exact ⟨by simp [strings_has_prefix, has_prefix, Bytes.has_prefix, atByte],
         by simp [strings_has_suffix, has_suffix, Bytes.has_suffix, equal_bridge],
         by simp [strings_match_at, atByte]⟩

/-- A string comparison uses the same first differing byte or prefix length
as the byte-view comparison, at the same loop fuel. -/
theorem typed_order_agrees (a b : Array UInt8) (fuel : Nat) :
    strings_order a b fuel = (Bytes.order a b fuel).map (fun o => match o with
      | .Less => Ordering.Less | .Equal => Ordering.Equal | .Greater => Ordering.Greater) := by
  let w (s : Array UInt8) (i : UInt32) := (Bytes.order_word s i fuel).getD 0
  have read (s : Array UInt8) (i : UInt32) : order_word s i fuel = some (w s i) := rfl
  have leaf (s : Array UInt8) (i : UInt32) : Bytes.order_word s i fuel = some (w s i) := rfl
  simp only [strings_order, order, Bytes.order, prefix_bridge, read, leaf,
    Bool.and_eq_true, decide_eq_true_eq]
  generalize (if a.size.toUInt32 < b.size.toUInt32 then a.size.toUInt32 else b.size.toUInt32) = n
  by_cases short : 8 ≤ n ∧ n ≤ 16
  · simp only [if_pos short, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    split <;> simp only [Option.bind_some]
    all_goals repeat' first | rfl | split
  · simp only [short, ↓reduceIte]
    cases Bytes.prefix_len a b n fuel with
    | none => rfl
    | some i =>
      by_cases inPrefix : i < n
      · by_cases byteLt : a[i.toNat]?.getD 0 < b[i.toNat]?.getD 0 <;> simp [inPrefix, byteLt]
      · by_cases shorter : a.size.toUInt32 < b.size.toUInt32 <;>
          by_cases same : a.size.toUInt32 = b.size.toUInt32 <;> simp [inPrefix, shorter, same]

/-- The typed string comparator realizes the total lexicographic order of its UTF-8 bytes. -/
theorem typed_order_spec (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel) :
    strings_order a b fuel = some (if a < b then .Less else if a = b then .Equal else .Greater) := by
  rw [typed_order_agrees, Bytes.order_spec a b fuel ha hb hf]
  repeat' first | rfl | split

/-- The checked byte-view API returns the sign of the typed string ordering. -/
theorem typed_order_checked (a b : Array UInt8) (fuel : Nat)
    (ha : Oak.Utf8Exec.valid a = true) (hb : Oak.Utf8Exec.valid b = true) :
    text_compare a b fuel = (strings_order a b fuel).map (fun o => match o with
      | .Less => (-1 : Int32) | .Equal => 0 | .Greater => 1) := by
  simp only [text_compare, text_require, ha, hb, strings_order, compare]
  cases order a b fuel with
  | none => rfl
  | some o => cases o <;> rfl

end Oak.Stdlib.Strings
