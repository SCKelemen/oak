import Oak.Stdlib.Utf8ScanLaws
import Oak.Utf8Flat

/-!
# The scalar restart after a clean vector prefix

A clean block may end inside a scalar. The locator backs up three bytes
and skips continuation bytes before resuming the scalar scan. The bytes
before that restart form complete scalars, even when the next block fails.
-/

namespace Oak.Stdlib.Utf8

open Oak.Utf8Validity (Seq Valid)
open Oak.Utf8Stream Oak.Utf8Flat

private theorem seq_same_tail {p q xs ys : List Nat} {a b : Nat}
    (hp : Seq p a) (hq : Seq q b) (eq : p ++ xs = q ++ ys) : xs = ys := by
  cases hp <;> cases hq <;> simp_all <;> omega

/-- Every complete scalar at the head of a valid prefix is forced by the bytes. -/
private theorem longest_prefix {p rest : List Nat} (hp : Valid p)
    (stop : ¬∃ head tail s, rest = head ++ tail ∧ Seq head s)
    {q tail : List Nat} (hq : Valid q) (eq : p ++ rest = q ++ tail) : q.length ≤ p.length := by
  induction hp generalizing q tail with
  | nil =>
    cases hq with
    | nil => simp
    | app h _ => exact False.elim (stop ⟨_, _, _, by simpa [List.append_assoc] using eq, h⟩)
  | @app s p v hs _ ih =>
    cases hq with
    | nil => simp
    | @app t q w ht hq =>
      simp only [List.append_assoc] at eq
      have e := seq_same_tail hs ht eq
      have widths : s.length = t.length := by
        have h := congrArg List.length eq
        simp only [List.length_append] at h
        have k := congrArg List.length e
        simp only [List.length_append] at k
        omega
      simpa [widths] using Nat.add_le_add_left (ih hq e) t.length

private theorem no_head_at_end {xs : List Nat} (h : xs = []) :
    ¬∃ head tail s, xs = head ++ tail ∧ Seq head s := by
  rintro ⟨head, tail, s, eq, seq⟩
  have := (Oak.Utf8Validity.seq_length_bounds seq).1
  rw [h] at eq
  have := congrArg List.length eq
  simp_all

private theorem offset_longest (src : Array UInt8) {r : Nat} (atR : ErrorOffset src 0 r)
    {k : Nat} (fits : k ≤ src.size) (good : Valid ((src.toList.map UInt8.toNat).take k)) :
    k ≤ r := by
  obtain ⟨_, bound, valid, stop⟩ := atR
  simp only [List.drop_zero, Nat.sub_zero] at valid
  let xs := src.toList.map UInt8.toNat
  have halted : ¬∃ head tail s, xs.drop r = head ++ tail ∧ Seq head s := by
    by_cases hr : r < src.size
    · exact stop hr
    · exact no_head_at_end (List.drop_of_length_le (by simp [xs]; omega))
  have h := longest_prefix valid halted good
    (show xs.take r ++ xs.drop r = xs.take k ++ xs.drop k by simp)
  simpa [List.length_take, Nat.min_eq_left fits, Nat.min_eq_left bound] using h

theorem ErrorOffset.unique {src : Array UInt8} {r q : Nat} (a : ErrorOffset src 0 r)
    (b : ErrorOffset src 0 q) : r = q :=
  Nat.le_antisymm (offset_longest src b a.2.1 (by simpa using a.2.2.1))
    (offset_longest src a b.2.1 (by simpa using b.2.2.1))

/-- Starting after a valid prefix preserves the absolute error offset. -/
theorem first_error_at_of_valid_prefix (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2 ^ 32) (enough : src.size + 1 < fuel) (within : start.toNat ≤ src.size)
    (good : Valid ((src.toList.map UInt8.toNat).take start.toNat)) :
    utf8_pkg_first_error_at src start fuel = utf8_pkg_first_error src fuel := by
  obtain ⟨r, ran, lo, _⟩ := first_error_at_spec src start fuel sizeFits (by omega)
  obtain ⟨q, full, all, _⟩ := first_error_spec src fuel sizeFits enough
  obtain ⟨left, right, tail, stop⟩ := lo
  rw [Nat.min_eq_left within] at left
  have valid : Valid ((src.toList.map UInt8.toNat).take r.toNat) := by
    rw [show r.toNat = start.toNat + (r.toNat - start.toNat) by omega, List.take_add]
    exact valid_append good tail
  have atR : ErrorOffset src 0 r.toNat := ⟨by simp, right, by simpa using valid, stop⟩
  rw [ran, full, UInt32.toNat_inj.mp (atR.unique all)]

/-- The byte representation shared with the block validator. -/
def vectorBytes (src : Array UInt8) : List (BitVec 8) := src.toList.map UInt8.toBitVec

private theorem byteAt_take (bs : List (BitVec 8)) {n k : Nat} (before : k < n) :
    byteAt (bs.take n) k = byteAt bs k := by
  simp [byteAt, List.getD_eq_getElem?_getD, before]

private theorem back_take (bs : List (BitVec 8)) {n k d : Nat} (bound : k ≤ n) (pos : 0 < d) :
    back (bs.take n) k d = back bs k d := by
  unfold back
  split
  · exact byteAt_take _ (by omega)
  · rfl

private theorem valid_prefix (bs : List (BitVec 8)) (n : Nat) (fits : n ≤ bs.length)
    (clean : ∀ k < n, flatError bs k = 0) (edge : BoundaryCtx (ctxAt bs n)) :
    Valid ((bs.take n).map BitVec.toNat) := by
  rw [← scan_valid, scan_all_zero_iff, ctxAfter_zero_eq, List.length_take, Nat.min_eq_left fits]
  refine ⟨?_, ?_⟩
  · intro k hk
    simpa only [flatError, byteAt_take bs hk, back_take bs (Nat.le_of_lt hk) (by decide : 0 < 3),
      back_take bs (Nat.le_of_lt hk) (by decide : 0 < 2), back_take bs (Nat.le_of_lt hk) (by decide : 0 < 1)]
      using clean k hk
  · simpa only [ctxAt, back_take bs (Nat.le_refl n) (by decide : 0 < 3),
      back_take bs (Nat.le_refl n) (by decide : 0 < 2), back_take bs (Nat.le_refl n) (by decide : 0 < 1)]
      using edge

theorem vector_byte (src : Array UInt8) (i : Nat) :
    byteAt (vectorBytes src) i = (src.getD i 0).toBitVec := by
  simp [byteAt, vectorBytes, List.getD_eq_getElem?_getD, Array.getD]
  split <;> simp_all

private theorem noncontinuation_boundary (p3 p2 p1 c : BitVec 8)
    (stop : c &&& 192 ≠ 128) (clean : laneError p3 p2 p1 c = 0) : Boundary p3 p2 p1 := by
  have table : ∀ i : Fin 256, (BitVec.ofNat 8 i.val) &&& 192 ≠ 128 →
      high2Tbl (BitVec.ofNat 8 i.val >>> 4) = 1 := by decide +kernel
  have same := table ⟨c.toNat, c.isLt⟩
  simp only [BitVec.ofNat_toNat] at same
  have row : high2Tbl (c >>> 4) = 1 := by simpa using same (by simpa using stop)
  apply (laneError_zero_byte ..).mp
  unfold laneError specialCases at clean ⊢
  rw [row] at clean
  exact clean

private theorem rewind_loop (src : Array UInt8) (off a : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2 ^ 32) (bound : a ≤ off) (fits : off.toNat ≤ src.size)
    (enough : off.toNat - a.toNat < fuel) :
    ∃ r, utf8_pkg_locate_from.loop1 src off src.size.toUInt32 a fuel = some r ∧
      a.toNat ≤ r.toNat ∧ r.toNat ≤ off.toNat ∧
      (∀ i, a.toNat ≤ i → i < r.toNat → src.getD i 0 &&& 192 = 128) ∧
      (r < off → src.getD r.toNat 0 &&& 192 ≠ 128) := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    by_cases before : a < off
    · have sizeNat : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
      have within : a < src.size.toUInt32 := by
        rw [UInt32.lt_iff_toNat_lt, sizeNat]
        rw [UInt32.lt_iff_toNat_lt] at before
        omega
      by_cases cont : src.getD a.toNat 0 &&& 192 = 128
      · have lt := UInt32.lt_iff_toNat_lt.mp before
        have next : (a + 1).toNat = a.toNat + 1 := by
          rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change a.toNat + 1 < 2 ^ 32; omega)]
          rfl
        obtain ⟨r, ran, left, right, skipped, stop⟩ := ih (a + 1)
          (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
        refine ⟨r, by simp only [utf8_pkg_locate_from.loop1, before, within, decide_true, Bool.true_and, beq_iff_eq, if_pos cont, ran], by omega, right, ?_, stop⟩
        intro i ai ir
        by_cases atA : i = a.toNat
        · simpa [atA] using cont
        · exact skipped i (by omega) ir
      · exact ⟨a, by simp only [utf8_pkg_locate_from.loop1, before, within, decide_true, Bool.true_and, beq_iff_eq, if_neg cont]; rfl, Nat.le_refl _,
          UInt32.le_iff_toNat_le.mp bound, fun i _ _ => by omega, fun _ => cont⟩
    · exact ⟨a, by simp [utf8_pkg_locate_from.loop1, before], Nat.le_refl _,
        UInt32.le_iff_toNat_le.mp bound, fun i _ _ => by omega, fun h => False.elim (before h)⟩

private theorem continuation_lt {x : UInt8} (h : x &&& 192 = 128) : x.toBitVec < 192#8 := by
  have tab : ∀ i : Fin 256, i.val.toUInt8 &&& 192 = 128 → i.val.toUInt8.toBitVec < 192#8 := by
    decide +kernel
  simpa using tab ⟨x.toNat, x.toNat_lt⟩ (by simpa using h)

/-- The scalar fallback extracted from `utf8.locate_from` returns the global
error offset after any prefix with zero lane errors. The prefix may end
inside a sequence, including one truncated at the end of the view. -/
theorem locate_from_spec (src : Array UInt8) (off : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2 ^ 32) (enough : src.size + 1 < fuel) (fits : off.toNat ≤ src.size)
    (clean : ∀ k < off.toNat, flatError (vectorBytes src) k = 0) :
    utf8_pkg_locate_from src off fuel = utf8_pkg_first_error src fuel := by
  let a := if off ≥ 3 then off - 3 else 0
  have beginNat : a.toNat = off.toNat - 3 := by
    dsimp [a]
    split
    · rw [UInt32.toNat_sub_of_le _ _ (by assumption)]
      rfl
    · rename_i h
      rw [ge_iff_le, UInt32.le_iff_toNat_le] at h
      change ¬3 ≤ off.toNat at h
      change 0 = off.toNat - 3
      omega
  obtain ⟨r, ran, lo, hi, skip, stop⟩ := rewind_loop src off a fuel sizeFits
    (UInt32.le_iff_toNat_le.mpr (by omega)) fits (by omega)
  let bs := vectorBytes src
  have edge : BoundaryCtx (ctxAt bs r.toNat) := by
    by_cases earlier : r < off
    · apply noncontinuation_boundary (c := byteAt bs r.toNat)
      · rw [vector_byte]
        intro mask
        exact stop earlier (UInt8.toBitVec_inj.mp mask)
      · exact clean r.toNat (UInt32.lt_iff_toNat_lt.mp earlier)
    · have atEnd : r.toNat = off.toNat := by rw [UInt32.lt_iff_toNat_lt] at earlier; omega
      have low (n : Nat) (pos : 0 < n) (small : n ≤ 3) : back bs r.toNat n < 192#8 := by
        unfold back
        split
        · rw [vector_byte]
          apply continuation_lt
          exact skip _ (by omega) (by omega)
        · decide
      have h3 := low 3 (by decide) (by decide)
      have h2 := low 2 (by decide) (by decide)
      exact ⟨BitVec.lt_trans h3 (by decide), BitVec.lt_trans h2 (by decide), low 1 (by decide) (by decide)⟩
  have hlen : bs.length = src.size := by simp [bs, vectorBytes]
  have valid := valid_prefix bs r.toNat (by omega) (fun k hk => clean k (by omega)) edge
  have eq := first_error_at_of_valid_prefix src r fuel sizeFits enough (by omega) (by
    simpa [bs, vectorBytes, List.map_take, List.map_map, Function.comp_def] using valid)
  dsimp [a] at ran
  simpa [utf8_pkg_locate_from, ran] using eq

end Oak.Stdlib.Utf8
