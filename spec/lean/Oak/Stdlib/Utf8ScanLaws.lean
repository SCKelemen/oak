import Oak.Stdlib.Utf8SequenceLaws

/-!
# Unicode semantics of the extracted scalar scans

The scalar step reads at most four bytes. The locator and counter combine
that step with the ASCII fast path. Their specifications use the same
`Seq` and `Valid` relations as the vector validator. Fuel is a parameter
of the Lean extraction. Oak views and their offsets fit in a `u32`.
-/

namespace Oak.Stdlib.Utf8
open Oak.Utf8Validity (Seq Valid)
set_option maxRecDepth 65536

private def suffix (src : Array UInt8) (i : Nat) : List Nat := (src.toList.map UInt8.toNat).drop i

private def window (src : Array UInt8) (i : Nat) : List Nat :=
  [(src.getD i 0).toNat, (src.getD (i + 1) 0).toNat, (src.getD (i + 2) 0).toNat, (src.getD (i + 3) 0).toNat]

private theorem take_window (src : Array UInt8) (i n : Nat) (within : i + n ≤ src.size) (four : n ≤ 4) :
    (window src i).take n = (suffix src i).take n := by
  apply List.ext_getElem
  · simp [window, suffix]; omega
  · intro j h₁ h₂
    have jn : j < n := by simp [window] at h₁; omega
    have ij : i + j < src.size := by omega
    simp only [suffix, List.getElem_take, List.getElem_drop, List.getElem_map, Array.getElem_toList]
    have cases_ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases_ with rfl | rfl | rfl | rfl <;> simp_all [window, Array.getD]

private theorem offset_add (i : UInt32) (k : Nat) (fits : i.toNat + k < 2 ^ 32) :
    (i + k.toUInt32).toNat = i.toNat + k := by
  have hk : k.toUInt32.toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_add, hk, Nat.mod_eq_of_lt fits]

private theorem tail_byte (src : Array UInt8) (i : UInt32) (k : Nat)
    (sizeFits : src.size < 2 ^ 32) (within : i.toNat < src.size) (small : k < 2 ^ 32) :
    (if k.toUInt32 < src.size.toUInt32 - i then src.getD (i + k.toUInt32).toNat 0 else 0) =
      src.getD (i.toNat + k) 0 := by
  have hs : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have kr : k.toUInt32.toNat = k := Nat.mod_eq_of_lt small
  have le : i ≤ src.size.toUInt32 := by rw [UInt32.le_iff_toNat_le, hs]; omega
  have remaining := UInt32.toNat_sub_of_le _ _ le
  by_cases inRange : i.toNat + k < src.size
  · have guard : k.toUInt32 < src.size.toUInt32 - i := by rw [UInt32.lt_iff_toNat_lt, remaining, hs, kr]; omega
    simp [guard, offset_add i k (by omega)]
  · have guard : ¬ k.toUInt32 < src.size.toUInt32 - i := by rw [UInt32.lt_iff_toNat_lt, remaining, hs, kr]; omega
    simp [guard, Array.getD, inRange]

private theorem step_width (src : Array UInt8) (i : UInt32) (fuel w : Nat)
    (sizeFits : src.size < 2 ^ 32) (within : i.toNat < src.size) (four : w ≤ 4)
    (kernel : utf8_sequence_width (src.getD i.toNat 0).toUInt32 (src.getD (i.toNat + 1) 0)
      (src.getD (i.toNat + 2) 0).toUInt32 (src.getD (i.toNat + 3) 0).toUInt32 fuel = some w.toUInt32) :
    utf8_pkg_step src i fuel = some (if i.toNat + w ≤ src.size then i + w.toUInt32 else i) := by
  have hs : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have le : i ≤ src.size.toUInt32 := by rw [UInt32.le_iff_toNat_le, hs]; omega
  have remaining := UInt32.toNat_sub_of_le _ _ le
  have wr : w.toUInt32.toNat = w := Nat.mod_eq_of_lt (by omega)
  have one : Nat.toUInt32 1 = 1 := rfl
  have two : Nat.toUInt32 2 = 2 := rfl
  have three : Nat.toUInt32 3 = 3 := rfl
  simp only [utf8_sequence_width, lead_index_mask, UInt8.toNat_toUInt32, decide_eq_true_eq] at kernel
  simp only [utf8_pkg_step, UInt8.toNat_toUInt32, decide_eq_true_eq, Bool.and_eq_true]
  generalize (UTF8_LEAD.getD (src.getD i.toNat 0).toNat 0).toUInt32 = info at kernel ⊢
  by_cases single : info ≤ 1
  · rw [if_pos single] at kernel ⊢
    have eq := Option.some.inj kernel
    have small : w ≤ 1 := by rw [eq, UInt32.le_iff_toNat_le, wr] at single; exact single
    simp [eq, show i.toNat + w ≤ src.size by omega]
  rw [if_neg single] at kernel ⊢
  change utf8_multibyte_width info _ _ _ fuel = some w.toUInt32 at kernel
  have tail_ : utf8_pkg_step_tail src i info fuel =
      some (if i.toNat + w ≤ src.size then i + w.toUInt32 else i) := by
    simp only [utf8_pkg_step_tail, decide_eq_true_eq, gt_iff_lt]
    have b1 := tail_byte src i 1 sizeFits within (by decide)
    have b2 := congrArg UInt8.toUInt32 (tail_byte src i 2 sizeFits within (by decide))
    have b3 := congrArg UInt8.toUInt32 (tail_byte src i 3 sizeFits within (by decide))
    simp only [one] at b1
    simp only [two, apply_ite, show (0 : UInt8).toUInt32 = 0 by decide] at b2
    simp only [three, apply_ite, show (0 : UInt8).toUInt32 = 0 by decide] at b3
    rw [b1, b2, b3, kernel]
    change some (if src.size.toUInt32 - i < w.toUInt32 then i else i + w.toUInt32) = _
    simp only [UInt32.lt_iff_toNat_lt, remaining, hs, wr]
    by_cases full : i.toNat + w ≤ src.size
    · simp [full, show ¬src.size - i.toNat < w by omega]
    · simp [full, show src.size - i.toNat < w by omega]
  by_cases full : (4 : UInt32) ≤ src.size.toUInt32 ∧ i ≤ src.size.toUInt32 - 4
  · have bound := full.2
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ full.1, hs] at bound
    have big := full.1
    rw [UInt32.le_iff_toNat_le, hs] at big
    change 4 ≤ src.size at big
    change i.toNat ≤ src.size - 4 at bound
    have off1 := offset_add i 1 (by omega)
    have off2 := offset_add i 2 (by omega)
    have off3 := offset_add i 3 (by omega)
    simp only [one] at off1
    simp only [two] at off2
    simp only [three] at off3
    simp only [if_pos full, off1, off2, off3, kernel, if_pos (show i.toNat + w ≤ src.size by omega)]
    rfl
  · simp [full, tail_]

/-- For every in-bounds offset, the extracted scalar step returns the same
offset on failure, or advances by the length of the unique well-formed
sequence starting there. The truncated tail uses only bytes in the view. -/
theorem step_spec (src : Array UInt8) (i : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2 ^ 32) (within : i.toNat < src.size) :
    ∃ w : Nat, i.toNat + w ≤ src.size ∧
      utf8_pkg_step src i fuel = some (i.toNat + w).toUInt32 ∧
      ∀ n, 0 < n → (w = n ↔ i.toNat + n ≤ src.size ∧
        ∃ scalar, Seq (((src.toList.map UInt8.toNat).drop i.toNat).take n) scalar) := by
  obtain ⟨k, four, kernel, spec⟩ := sequence_width_spec
    (src.getD i.toNat 0) (src.getD (i.toNat + 1) 0) (src.getD (i.toNat + 2) 0) (src.getD (i.toNat + 3) 0) fuel
  have step := step_width src i fuel k sizeFits within four kernel
  let w := if i.toNat + k ≤ src.size then k else 0
  have fit : i.toNat + w ≤ src.size := by dsimp [w]; split <;> omega
  refine ⟨w, fit, ?_, ?_⟩
  · rw [step]
    by_cases enough : i.toNat + k ≤ src.size
    · simp [w, enough]
    · simp [w, enough]
  · intro n pos
    constructor
    · rintro rfl
      have kw : k = w := by
        by_cases enough : i.toNat + k ≤ src.size
        · simp [w, enough]
        · simp [w, enough] at pos
      have good := (spec w pos (by omega)).mp kw
      change ∃ s, Seq ((window src i.toNat).take w) s at good
      rw [take_window src i.toNat w fit (by omega)] at good
      exact ⟨fit, good⟩
    · rintro ⟨nr, s, seq⟩
      have ns := Oak.Utf8Validity.seq_length_bounds seq
      simp [Nat.min_eq_left (show n ≤ src.size - i.toNat by omega)] at ns
      have view := take_window src i.toNat n nr ns.2
      have good : ∃ s, Seq ((window src i.toNat).take n) s := ⟨s, view ▸ seq⟩
      have kn := (spec n pos ns.2).mpr good
      simp [w, kn, nr]

private theorem valid_step_iff (xs : List Nat) (w : Nat) (nonempty : xs ≠ [])
    (spec : ∀ n, 0 < n → (w = n ↔ n ≤ xs.length ∧ ∃ s, Seq (xs.take n) s)) :
    Valid xs ↔ 0 < w ∧ Valid (xs.drop w) := by
  constructor
  · intro h
    cases h with
    | nil => contradiction
    | @app seq rest s head tail =>
      have pos := (Oak.Utf8Validity.seq_length_bounds head).1
      have eq : w = seq.length := (spec _ pos).mpr ⟨by simp, s, by simpa using head⟩
      exact ⟨eq ▸ pos, by simpa [eq] using tail⟩
  · rintro ⟨pos, tail⟩
    obtain ⟨_, s, head⟩ := (spec w pos).mp rfl
    simpa using Valid.app head tail

private theorem valid_suffix_step (src : Array UInt8) (a w : Nat) (inside : a < src.size)
    (spec : ∀ n, 0 < n → (w = n ↔ a + n ≤ src.size ∧ ∃ s, Seq ((suffix src a).take n) s)) :
    Valid (suffix src a) ↔ 0 < w ∧ Valid ((suffix src a).drop w) := by
  have len : (suffix src a).length = src.size - a := by simp [suffix]
  have nonempty : suffix src a ≠ [] := by intro h; rw [h] at len; simp at len; omega
  apply valid_step_iff _ _ nonempty
  intro n pos
  rw [len, spec n pos]
  exact and_congr_left fun _ => by omega

private theorem suffix_drop (src : Array UInt8) (i n : Nat) :
    (suffix src i).drop n = suffix src (i + n) := by simp [suffix]

private theorem valid_ascii_cons (a : Nat) (rest : List Nat) (ascii : a < 128) :
    Valid (a :: rest) ↔ Valid rest := by
  constructor
  · intro valid
    generalize eq : a :: rest = xs at valid
    cases valid with
    | nil => simp at eq
    | app head tail =>
      cases head <;> simp at eq <;> obtain ⟨rfl, rfl⟩ := eq <;> first | assumption | omega
  · intro valid
    exact Valid.app (Seq.ascii (by omega)) valid

private theorem skip_ascii (src : Array UInt8) (a b : Nat) (order : a ≤ b) (fits : b ≤ src.size)
    (ascii : ∀ i, a ≤ i → i < b → src.getD i 0 < 128) :
    Valid (suffix src a) ↔ Valid (suffix src b) := by
  by_cases eq : a = b
  · simp [eq]
  · have within : a < src.size := by omega
    have head : suffix src a = (src.getD a 0).toNat :: suffix src (a + 1) := by
      unfold suffix
      rw [List.drop_eq_getElem_cons (by simpa using within)]
      simp [Array.getD, within]
    have low := ascii a (Nat.le_refl _) (by omega)
    rw [head, valid_ascii_cons _ _ (by simpa [UInt8.lt_iff_toNat_lt] using low)]
    exact skip_ascii src (a + 1) b (by omega) fits (fun i ai ib => ascii i (by omega) ib)
termination_by b - a

theorem valid_append {xs ys : List Nat} (hx : Valid xs) (hy : Valid ys) :
    Valid (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | app head _ ih => simpa [List.append_assoc] using Valid.app head ih

private theorem join_prefix (src : Array UInt8) {a b r : Nat} (ab : a ≤ b) (br : b ≤ r)
    (first : Valid ((suffix src a).take (b - a))) (second : Valid ((suffix src b).take (r - b))) :
    Valid ((suffix src a).take (r - a)) := by
  rw [show r - a = (b - a) + (r - b) by omega, List.take_add, suffix_drop, Nat.add_sub_of_le ab]
  exact valid_append first second

private theorem ascii_prefix (src : Array UInt8) {a b : Nat} (ab : a ≤ b) (fits : b ≤ src.size)
    (ascii : ∀ i, a ≤ i → i < b → src.getD i 0 < 128) :
    ∀ x ∈ (suffix src a).take (b - a), x < 128 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have offset : a + j < b := by simp [suffix] at hj; omega
  have inside : a + j < src.size := by omega
  have low := ascii (a + j) (by omega) offset
  simpa [suffix, Array.getD, inside, UInt8.lt_iff_toNat_lt] using low

/-- From the given start, complete scalars reach the result. The result is
the end of the view or the first position where no complete scalar begins.
All offsets are relative to the original view. -/
def ErrorOffset (src : Array UInt8) (start result : Nat) : Prop :=
  min start src.size ≤ result ∧ result ≤ src.size ∧
    Valid (((src.toList.map UInt8.toNat).drop start).take (result - start)) ∧
    (result < src.size → ¬∃ head rest s, (src.toList.map UInt8.toNat).drop result = head ++ rest ∧ Seq head s)

private theorem scalar_loop (src : Array UInt8) (sizeFits : src.size < 2 ^ 32)
    (fuel : Nat) (a : UInt32) (within : a.toNat ≤ src.size) (enough : src.size - a.toNat + 1 < fuel) :
    ∃ r, utf8_pkg_scalar_error_at.loop1 src a src.size.toUInt32 (decide (a ≥ src.size.toUInt32)) fuel =
          some (r, r, true) ∧
      ErrorOffset src a.toNat r.toNat ∧ (r = src.size.toUInt32 ↔ Valid (suffix src a.toNat)) := by
  have hs : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    by_cases before : a.toNat < src.size
    · have moving : ¬a ≥ src.size.toUInt32 := by intro h; rw [ge_iff_le, UInt32.le_iff_toNat_le, hs] at h; omega
      obtain ⟨w, fit, step, spec⟩ := step_spec src a fuel sizeFits before
      have valid := valid_suffix_step src a.toNat w before spec
      cases w with
      | zero =>
        have diff : a ≠ src.size.toUInt32 := by intro h; rw [h, hs] at before; omega
        have invalid : ¬Valid (suffix src a.toNat) := by simp at valid; exact valid
        cases fuel with
        | zero => omega
        | succ k =>
          refine ⟨a, by simp [utf8_pkg_scalar_error_at.loop1, moving, step],
            ⟨by simp [within], within, by simp [Valid.nil], ?_⟩, by simp [diff, invalid]⟩
          rintro _ ⟨head, rest, s, eq, seq⟩
          have pos := (Oak.Utf8Validity.seq_length_bounds seq).1
          have inView : a.toNat + head.length ≤ src.size := by
            change suffix src a.toNat = _ at eq
            have len : (suffix src a.toNat).length = src.size - a.toNat := by simp [suffix]
            rw [eq, List.length_append] at len
            omega
          have width := (spec head.length pos).mpr ⟨inView, s, by simp [eq]; exact seq⟩
          omega
      | succ w =>
        let next := (a.toNat + (w + 1)).toUInt32
        have nextNat : next.toNat = a.toNat + (w + 1) := Nat.mod_eq_of_lt (by omega)
        have advance : next ≠ a := by intro h; rw [h] at nextNat; omega
        obtain ⟨r, done_, ⟨left, right, restValid, stop⟩, verdict⟩ := ih next (by omega) (by omega)
        rw [Nat.min_eq_left (show next.toNat ≤ src.size by omega)] at left
        refine ⟨r, ?_, ⟨by simp [within]; omega, right, ?_, stop⟩, ?_⟩
        · change utf8_pkg_step src a fuel = some next at step
          simpa [utf8_pkg_scalar_error_at.loop1, moving, step, advance] using done_
        · obtain ⟨_, s, seq⟩ := (spec (w + 1) (by omega)).mp rfl
          apply join_prefix src (b := next.toNat) (by omega) left _ restValid
          rw [show next.toNat - a.toNat = w + 1 by omega]
          simpa [suffix] using Valid.app (rest := []) seq Valid.nil
        · rw [nextNat] at verdict
          exact verdict.trans (by simpa [suffix_drop] using valid.symm)
    · have eq : a = src.size.toUInt32 := UInt32.toNat_inj.mp (by omega)
      have valid : Valid (suffix src a.toNat) := by
        simpa [suffix, List.drop_of_length_le (show (src.toList.map UInt8.toNat).length ≤ a.toNat by simp; omega)] using Valid.nil
      exact ⟨a, by simp [eq, utf8_pkg_scalar_error_at.loop1], ⟨Nat.min_le_left _ _, within, by simp [Valid.nil], fun h => False.elim (before h)⟩, ⟨fun _ => valid, fun _ => eq⟩⟩

/-- The public scalar locator always returns an offset, including for a start
inside a sequence or past the end. The length verdict is equivalent to the
Unicode validity of the suffix. -/
theorem first_error_at_spec (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2 ^ 32) (enough : src.size - start.toNat + 1 < fuel) :
    ∃ r, utf8_pkg_first_error_at src start fuel = some r ∧ ErrorOffset src start.toNat r.toNat ∧
      (r = src.size.toUInt32 ↔ Valid ((src.toList.map UInt8.toNat).drop start.toNat)) := by
  have hs : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  by_cases within : start.toNat ≤ src.size
  · obtain ⟨b, ascii, order, fit, low, _⟩ := ascii_end_spec src start fuel sizeFits within (by omega)
    obtain ⟨r, loop, ⟨lower, upper, restValid, stop⟩, verdict⟩ := scalar_loop src sizeFits fuel b fit (by omega)
    rw [Nat.min_eq_left fit] at lower
    refine ⟨r, by simp [utf8_pkg_first_error_at, utf8_pkg_scalar_error_at, ascii, loop],
      ⟨by simp [within]; omega, upper, ?_, stop⟩, verdict.trans (skip_ascii src _ _ order fit low).symm⟩
    exact join_prefix src order lower
      (Oak.Utf8Validity.ascii_valid _ (fun x hx => by have := ascii_prefix src order fit low x hx; omega)) restValid
  · cases fuel with
    | zero => omega
    | succ k =>
      have past : src.size ≤ start.toNat := by omega
      have empty : (src.toList.map UInt8.toNat).drop start.toNat = [] := List.drop_of_length_le (by simpa using past)
      exact ⟨src.size.toUInt32, first_error_at_past_end src start k sizeFits past,
        by simp [ErrorOffset, hs, empty, Valid.nil, Nat.min_eq_right past], by simp [empty, Valid.nil]⟩

/-- The zero-start entry point reports the end exactly for a valid view. -/
theorem first_error_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : src.size + 1 < fuel) :
    ∃ r, utf8_pkg_first_error src fuel = some r ∧ ErrorOffset src 0 r.toNat ∧
      (r = src.size.toUInt32 ↔ Valid (src.toList.map UInt8.toNat)) := by
  obtain ⟨r, ran, where_, valid⟩ := first_error_at_spec src 0 fuel sizeFits (by simpa using enough)
  exact ⟨r, by simp [utf8_pkg_first_error, ran], where_, by simpa using valid⟩

/-- Every complete Unicode scalar has one lead byte, including ASCII. -/
def scalarStarts (xs : List Nat) : Nat := xs.countP fun b => decide (b < 128 ∨ 192 ≤ b)

theorem scalarStarts_seq {xs : List Nat} {s : Nat} (seq : Seq xs s) : scalarStarts xs = 1 := by
  cases seq <;> simp [scalarStarts, List.countP_cons] <;> (repeat' split) <;> omega

theorem scalarStarts_le_length (xs : List Nat) : scalarStarts xs ≤ xs.length :=
  List.countP_le_length

private theorem starts_split (src : Array UInt8) (a n : Nat) :
    scalarStarts (suffix src a) =
      scalarStarts ((suffix src a).take n) + scalarStarts (suffix src (a + n)) := by
  rw [←suffix_drop]
  simp [scalarStarts, ←List.countP_append]

private noncomputable def expectedCount (xs : List Nat) (total : Nat) : Result_u32_Utf8Error := by
  classical
  exact if Valid xs then .Ok (total + scalarStarts xs).toUInt32 else .Err .InvalidEncoding

private theorem expected_advance (src : Array UInt8) (a b k total : Nat)
    (valid : Valid (suffix src a) ↔ Valid (suffix src b))
    (count : scalarStarts (suffix src a) = k + scalarStarts (suffix src b)) :
    expectedCount (suffix src b) (total + k) = expectedCount (suffix src a) total := by
  unfold expectedCount
  by_cases h : Valid (suffix src a)
  · simp [h, valid.mp h, count, Nat.add_assoc]
  · have hb : ¬Valid (suffix src b) := fun v => h (valid.mpr v)
    simp [h, hb]

private def finishCount (state : UInt32 × UInt32 × Bool) : Result_u32_Utf8Error :=
  if state.2.2 then .Ok state.2.1 else .Err .InvalidEncoding

private theorem count_loop (src : Array UInt8) (sizeFits : src.size < 2 ^ 32)
    (fuel : Nat) (a : UInt32) (total : Nat) (within : a.toNat ≤ src.size)
    (enough : src.size - a.toNat + 1 < fuel) :
    (utf8_pkg_count.loop1 src a total.toUInt32 true fuel).map finishCount =
      some (expectedCount (suffix src a.toNat) total) := by
  have hs : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction fuel generalizing a total with
  | zero => omega
  | succ fuel ih =>
    by_cases before : a < src.size.toUInt32
    · have inside : a.toNat < src.size := by simpa [UInt32.lt_iff_toNat_lt, hs] using before
      by_cases ascii : src.getD a.toNat 0 < 128
      · let next := a + 1
        have nextNat : next.toNat = a.toNat + 1 := offset_add a 1 (by omega)
        let probe := decide (next < src.size.toUInt32) && decide (src.getD next.toNat 0 < 128)
        let pairEnd := next + 1
        let probeThird := decide (pairEnd < src.size.toUInt32) && decide (src.getD pairEnd.toNat 0 < 128)
        have chunk : ∃ b, (if probe then (if probeThird then utf8_pkg_ascii_end src a fuel else some pairEnd)
            else some next) = some b ∧
            a.toNat < b.toNat ∧ b.toNat ≤ src.size ∧
            ∀ i, a.toNat ≤ i → i < b.toNat → src.getD i 0 < 128 := by
          by_cases test : probe = true
          · obtain ⟨inNext, lowNext⟩ := Bool.and_eq_true_iff.mp test
            have room : next.toNat < src.size := by
              simpa [UInt32.lt_iff_toNat_lt, hs] using of_decide_eq_true inNext
            have pairNat : pairEnd.toNat = next.toNat + 1 := offset_add next 1 (by omega)
            by_cases third : probeThird = true
            · obtain ⟨b, ran, ordered, fit, low, stop⟩ := ascii_end_spec src a fuel sizeFits within (by omega)
              have adv : a.toNat < b.toNat := by
                rcases stop with end_ | high
                · omega
                · by_cases same : a.toNat = b.toNat
                  · rw [←same] at high
                    rw [UInt8.lt_iff_toNat_lt] at ascii
                    rw [UInt8.le_iff_toNat_le] at high
                    omega
                  · omega
              exact ⟨b, by simp [test, third, ran], adv, fit, low⟩
            · refine ⟨pairEnd, by simp [test, third], by omega, by omega, ?_⟩
              intro i left right
              rcases (show i = a.toNat ∨ i = next.toNat by omega) with rfl | rfl
              · exact ascii
              · exact of_decide_eq_true lowNext
          · refine ⟨next, by simp [test], by omega, by omega, ?_⟩
            intro i left right
            have eq : i = a.toNat := by omega
            simpa [eq] using ascii
        obtain ⟨b, chunk, adv, fit, low⟩ := chunk
        let k := b.toNat - a.toNat
        have ab : a.toNat + k = b.toNat := Nat.add_sub_of_le (by omega)
        have delta : b - a = k.toUInt32 := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega)]
          exact (Nat.mod_eq_of_lt (show k < 2 ^ 32 by dsimp [k]; omega)).symm
        have inc : total.toUInt32 + (b - a) = (total + k).toUInt32 := by rw [delta]; exact (UInt32.ofNat_add ..).symm
        have countRun : scalarStarts ((suffix src a.toNat).take k) = k := by
          rw [scalarStarts, List.countP_eq_length.mpr (fun x hx => by
            simp [ascii_prefix src (Nat.le_of_lt adv) fit low x hx])]
          simp [suffix, Nat.min_eq_left (show k ≤ src.size - a.toNat by omega)]
        have result := expected_advance src a.toNat b.toNat k total
          (skip_ascii src _ _ (by omega) fit low) (by simpa [ab, countRun] using starts_split src a.toNat k)
        have rest := ih b (total + k) fit (by omega)
        rw [←result, ←rest]
        simp only [utf8_pkg_count.loop1, before, ascii, decide_true, Bool.and_true, if_true]
        simp only [bind_pure]
        change (if probe then (if probeThird then utf8_pkg_ascii_end src a fuel else pure pairEnd)
          else pure next) = some b at chunk
        dsimp only [probeThird, pairEnd, probe, next] at chunk
        rw [chunk]
        change (utf8_pkg_count.loop1 src b (total.toUInt32 + (b - a)) true fuel).map finishCount = _
        rw [inc]
      · obtain ⟨w, fit, step, spec⟩ := step_spec src a fuel sizeFits inside
        have valid := valid_suffix_step src a.toNat w inside spec
        cases w with
        | zero =>
          have invalid : ¬Valid (suffix src a.toNat) := by simpa using valid
          cases fuel with
          | zero => omega
          | succ k =>
            rw [utf8_pkg_count.loop1]
            simp only [before, ascii, decide_true, decide_false, Bool.and_true, if_true,
              Bool.false_eq_true, if_false]
            simp [step, utf8_pkg_count.loop1, finishCount, expectedCount, invalid]
        | succ w =>
          let next := (a.toNat + (w + 1)).toUInt32
          have nextNat : next.toNat = a.toNat + (w + 1) := Nat.mod_eq_of_lt (by omega)
          have advance : next ≠ a := by intro eq; rw [eq] at nextNat; omega
          obtain ⟨_, s, seq⟩ := (spec _ (by omega)).mp rfl
          have one : scalarStarts ((suffix src a.toNat).take (w + 1)) = 1 := scalarStarts_seq seq
          have result := expected_advance src a.toNat next.toNat 1 total
            (by simpa [nextNat, suffix_drop] using valid) (by simpa [nextNat, one] using starts_split src a.toNat (w + 1))
          have rest := ih next (total + 1) (by omega) (by omega)
          change utf8_pkg_step src a fuel = some next at step
          have inc : (total + 1).toUInt32 = total.toUInt32 + 1 := UInt32.ofNat_add ..
          rw [←result, ←rest, inc]
          rw [utf8_pkg_count.loop1]
          simp only [before, ascii, decide_true, decide_false, Bool.and_true, if_true, Bool.false_eq_true, if_false]
          simp [step, advance]
    · have end_ : src.size ≤ a.toNat := by simpa [UInt32.lt_iff_toNat_lt, hs] using before
      have empty : suffix src a.toNat = [] := List.drop_of_length_le (by simpa using end_)
      simp [utf8_pkg_count.loop1, before, finishCount, empty, expectedCount, Valid.nil, scalarStarts]

/-- The optimized counter returns the number of scalar values in a valid
view. Every other view returns the package's encoding error. -/
theorem count_spec (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : src.size + 1 < fuel) :
    let xs := src.toList.map UInt8.toNat
    (Valid xs → utf8_pkg_count src fuel = some (.Ok (scalarStarts xs).toUInt32)) ∧
    (¬Valid xs → utf8_pkg_count src fuel = some (.Err .InvalidEncoding)) := by
  have run := count_loop src sizeFits fuel 0 0 (by simp) (by simpa using enough)
  have compiled : utf8_pkg_count src fuel = (utf8_pkg_count.loop1 src 0 0 true fuel).map finishCount := by
    cases h : utf8_pkg_count.loop1 src 0 0 true fuel with
    | none => simp [utf8_pkg_count, h]
    | some v =>
      obtain ⟨a, n, ok⟩ := v
      simp [utf8_pkg_count, h, finishCount]
  rw [compiled]
  constructor <;> intro h <;> simpa [suffix, expectedCount, h] using run

end Oak.Stdlib.Utf8
