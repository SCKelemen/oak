import Oak.Stdlib.StrconvDecimalLaws

/-!
# Oak.Stdlib.StrconvScanLaws — the decimal scanner of the extracted `strconv`

`scan_decimal` is characterized completely against unbounded `Nat`
arithmetic: the value it returns is the Horner value of the digits it
consumed, never a wrapped one, and each of its three states holds exactly
when the input has the corresponding shape.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The byte is an ASCII decimal digit. -/
def IsDigit (b : UInt8) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57

/-- The mathematical value of the `n` bytes at `s` read as decimal digits. -/
def decimal_value (src : Array UInt8) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => decimal_value src s n * 10 + ((src.getD (s + n) 0).toNat - 48)

/-- The scanner's contract for a scan from `start` under the inclusive bound
`bound`. Every byte in `[start, end)` is a digit, the value is their exact
decimal value and does not exceed the bound, and the state says why the
scan stopped: `Digits` at the end of input or before a non-digit, after at
least one digit; `NoDigits` when there is no digit at `start`; `OutOfRange`
at a digit whose inclusion would exceed the bound. -/
def Scanned (src : Array UInt8) (start bound : Nat) (r : Scan) : Prop :=
  start ≤ r.end_.toNat ∧
  (∀ j, start ≤ j → j < r.end_.toNat → IsDigit (src.getD j 0)) ∧
  r.value.toNat = decimal_value src start (r.end_.toNat - start) ∧
  r.value.toNat ≤ bound ∧
  (r.state = ScanState.Digits →
    start < r.end_.toNat ∧ r.end_.toNat ≤ src.size ∧
      (r.end_.toNat < src.size → ¬ IsDigit (src.getD r.end_.toNat 0))) ∧
  (r.state = ScanState.NoDigits →
    r.end_.toNat = start ∧ (start < src.size → ¬ IsDigit (src.getD start 0))) ∧
  (r.state = ScanState.OutOfRange →
    r.end_.toNat < src.size ∧ IsDigit (src.getD r.end_.toNat 0) ∧
      bound < r.value.toNat * 10 + ((src.getD r.end_.toNat 0).toNat - 48))

/-- The wrapped subtraction the scanner uses classifies digits exactly. -/
theorem digit_test (b : UInt8) : (b - 48 < (10 : UInt8)) ↔ IsDigit b := by
  have hb := b.toNat_lt
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_sub]
  change (2 ^ 8 - 48 + b.toNat) % 2 ^ 8 < 10 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57
  omega

theorem digit_value (b : UInt8) (h : IsDigit b) : (b - 48).toUInt64.toNat = b.toNat - 48 := by
  have hb := b.toNat_lt
  obtain ⟨h1, h2⟩ := h
  rw [UInt8.toNat_toUInt64, UInt8.toNat_sub]
  change (2 ^ 8 - 48 + b.toNat) % 2 ^ 8 = _
  omega

/-- The range test the scanner performs before multiplying is exactly the
unbounded comparison against `cut * 10 + limit`. -/
theorem range_test (value cut limit digit : UInt64) (hl : limit.toNat < 10) (hd : digit.toNat < 10) :
    ((decide (value < cut)) || ((value == cut) && (decide (digit ≤ limit)))) = true ↔
      value.toNat * 10 + digit.toNat ≤ cut.toNat * 10 + limit.toNat := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  omega

/-- The scan loop, from any state satisfying its invariant, terminates in a
state satisfying the contract. -/
theorem scan_decimal_loop (src : Array UInt8) (cut limit : UInt64) (start : Nat)
    (hsize : src.size < 4294967296) (hl : limit.toNat < 10)
    (hbound : cut.toNat * 10 + limit.toNat < 18446744073709551616) :
    ∀ (fuel : Nat) (at_ : UInt32) (value : UInt64) (state : ScanState) (more : Bool),
      start ≤ at_.toNat →
      (∀ j, start ≤ j → j < at_.toNat → IsDigit (src.getD j 0)) →
      value.toNat = decimal_value src start (at_.toNat - start) →
      value.toNat ≤ cut.toNat * 10 + limit.toNat →
      (more = true → at_.toNat < src.size ∧
        ((at_.toNat = start ∧ state = ScanState.NoDigits) ∨ (start < at_.toNat ∧ state = ScanState.Digits))) →
      (more = false → Scanned src start (cut.toNat * 10 + limit.toNat) { value := value, end_ := at_, state := state }) →
      0 < fuel → (more = true → src.size - at_.toNat < fuel) →
      ∃ at' value' state' more',
        scan_decimal.loop1 src cut limit src.size.toUInt32 at_ value state more fuel = some (at', value', state', more') ∧
        Scanned src start (cut.toNat * 10 + limit.toNat) { value := value', end_ := at', state := state' } := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro at_ value state more hs hall hval hle hmore hdone _ hfuel
    unfold scan_decimal.loop1
    cases more with
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure]
      exact ⟨at_, value, state, false, rfl, hdone rfl⟩
    | true =>
      obtain ⟨hlt, hstate⟩ := hmore rfl
      have hf := hfuel rfl
      have hn := size_toUInt32_toNat src hsize
      have hnext : (at_ + 1).toNat = at_.toNat + 1 := by
        rw [UInt32.toNat_add]
        exact Nat.mod_eq_of_lt (by change at_.toNat + 1 < 4294967296; omega)
      simp only [ite_true, bind, pure, Option.bind]
      by_cases hd : (src.getD at_.toNat 0 - 48 < (10 : UInt8))
      · have hdig := (digit_test _).mp hd
        have hdv := digit_value _ hdig
        have hd10 : (src.getD at_.toNat 0 - 48).toUInt64.toNat < 10 := by
          rw [hdv]; have := hdig.2; omega
        by_cases hr : value.toNat * 10 + (src.getD at_.toNat 0 - 48).toUInt64.toNat ≤ cut.toNat * 10 + limit.toNat
        · have hb := (range_test value cut limit _ hl hd10).mpr hr
          have hnv : (value * 10 + (src.getD at_.toNat 0 - 48).toUInt64).toNat =
              value.toNat * 10 + (src.getD at_.toNat 0 - 48).toUInt64.toNat := by
            rw [UInt64.toNat_add, UInt64.toNat_mul]
            change (value.toNat * 10 % 18446744073709551616 + _) % 18446744073709551616 = _
            omega
          have hi := ih (at_ + 1) (value * 10 + (src.getD at_.toNat 0 - 48).toUInt64) ScanState.Digits
            (decide (at_ + 1 < src.size.toUInt32))
            (by rw [hnext]; omega)
            (by
              intro j h1 h2
              rw [hnext] at h2
              by_cases hj : j = at_.toNat
              · subst hj; exact hdig
              · exact hall j h1 (by omega))
            (by
              rw [hnv, hnext, hdv, hval]
              have he : at_.toNat + 1 - start = (at_.toNat - start) + 1 := by omega
              rw [he, decimal_value]
              have hp : start + (at_.toNat - start) = at_.toNat := by omega
              rw [hp])
            (by rw [hnv]; exact hr)
            (by
              intro hm
              have : at_.toNat + 1 < src.size := by
                have := of_decide_eq_true hm
                rw [UInt32.lt_iff_toNat_lt, hnext, hn] at this
                exact this
              rw [hnext]
              exact ⟨this, Or.inr ⟨by omega, rfl⟩⟩)
            (by
              intro hm
              have hge : src.size ≤ at_.toNat + 1 := by
                have := of_decide_eq_false hm
                rw [UInt32.lt_iff_toNat_lt, hnext, hn] at this
                omega
              refine ⟨by simp only [hnext]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro j h1 h2
                simp only [hnext] at h2
                by_cases hj : j = at_.toNat
                · subst hj; exact hdig
                · exact hall j h1 (by omega)
              · simp only [hnv, hnext, hdv, hval]
                have he : at_.toNat + 1 - start = (at_.toNat - start) + 1 := by omega
                rw [he, decimal_value]
                have hp : start + (at_.toNat - start) = at_.toNat := by omega
                rw [hp]
              · simp only [hnv]; exact hr
              · intro _
                simp only [hnext]
                exact ⟨by omega, by omega, fun h => by omega⟩
              · intro h; cases h
              · intro h; cases h)
            (by omega)
            (by intro _; rw [hnext]; omega)
          simp only [hd, decide_true, ite_true, hb]
          exact hi
        · have hb : ((decide (value < cut)) || ((value == cut) &&
              (decide ((src.getD at_.toNat 0 - 48).toUInt64 ≤ limit)))) = false := by
            cases hx : ((decide (value < cut)) || ((value == cut) &&
              (decide ((src.getD at_.toNat 0 - 48).toUInt64 ≤ limit))))
            · rfl
            · exact absurd ((range_test value cut limit _ hl hd10).mp hx) hr
          have hi := ih at_ value ScanState.OutOfRange false hs hall hval hle
            (by intro h; cases h)
            (by
              intro _
              refine ⟨hs, hall, hval, hle, ?_, ?_, ?_⟩
              · intro h; cases h
              · intro h; cases h
              · intro _
                refine ⟨hlt, hdig, ?_⟩
                simp only
                rw [← hdv]
                omega)
            (by omega)
            (by intro h; cases h)
          simp only [hd, decide_true, ite_true, hb, Bool.false_eq_true, ite_false]
          exact hi
      · have hnd : ¬ IsDigit (src.getD at_.toNat 0) := fun h => hd ((digit_test _).mpr h)
        have hi := ih at_ value state false hs hall hval hle
          (by intro h; cases h)
          (by
            intro _
            refine ⟨hs, hall, hval, hle, ?_, ?_, ?_⟩
            · intro h
              rcases hstate with ⟨_, h2⟩ | ⟨h1, _⟩
              · simp only at h; rw [h2] at h; cases h
              · exact ⟨h1, by simp only; omega, fun _ => hnd⟩
            · intro h
              rcases hstate with ⟨h1, _⟩ | ⟨_, h2⟩
              · simp only
                exact ⟨h1, fun _ => by rw [← h1]; exact hnd⟩
              · simp only at h; rw [h2] at h; cases h
            · intro h
              rcases hstate with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (simp only at h; rw [h2] at h; cases h))
          (by omega)
          (by intro h; cases h)
        simp only [hd, decide_false, Bool.false_eq_true, ite_false]
        exact hi

/-- `scan_decimal` terminates on every input with fuel above the input
length and returns a scan satisfying the contract for the bound
`cut * 10 + limit`. -/
theorem scan_decimal_spec (src : Array UInt8) (start : UInt32) (cut limit : UInt64) (fuel : Nat)
    (hsize : src.size < 4294967296) (hl : limit.toNat < 10)
    (hbound : cut.toNat * 10 + limit.toNat < 18446744073709551616) (hfuel : src.size < fuel) :
    ∃ r, scan_decimal src start cut limit fuel = some r ∧
      Scanned src start.toNat (cut.toNat * 10 + limit.toNat) r := by
  have hn := size_toUInt32_toNat src hsize
  obtain ⟨at', value', state', more', hloop, hpost⟩ :=
    scan_decimal_loop src cut limit start.toNat hsize hl hbound fuel start 0 ScanState.NoDigits
      (decide (start < src.size.toUInt32)) (Nat.le_refl _) (fun j h1 h2 => by omega)
      (by simp [decimal_value]) (by simp)
      (by
        intro hm
        have := of_decide_eq_true hm
        rw [UInt32.lt_iff_toNat_lt, hn] at this
        exact ⟨this, Or.inl ⟨rfl, rfl⟩⟩)
      (by
        intro hm
        have hge : src.size ≤ start.toNat := by
          have := of_decide_eq_false hm
          rw [UInt32.lt_iff_toNat_lt, hn] at this
          omega
        refine ⟨Nat.le_refl _, fun j h1 h2 => by simp only at h2; omega, by simp [decimal_value], by simp, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro _; exact ⟨rfl, fun h => by omega⟩
        · intro h; cases h)
      (by omega) (by intro _; omega)
  refine ⟨{ value := value', end_ := at', state := state' }, ?_, hpost⟩
  unfold scan_decimal
  simp only [bind, pure, Option.bind, hloop]

end Oak.Stdlib.Strconv
