import Oak.Stdlib.UrlExtracted

namespace Oak.Stdlib.Url

/-- Mathematical base-ten fold on a range of ASCII digits, with unbounded arithmetic. -/
def decimalValue (src : Array UInt8) (start : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    decimalValue src (start + 1) n (acc * 10 + ((src.getD start 0).toNat - 48))

private theorem decimal_mono (src : Array UInt8) (start width acc : Nat) :
    acc ≤ decimalValue src start width acc := by
  induction width generalizing start acc with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold decimalValue
    exact Nat.le_trans (by omega) (ih _ _)

def portResult (n : Nat) : Option_u32 := if n ≤ 65535 then .Some n.toUInt32 else .None
private def report (pair : UInt32 × UInt32) : Option_u32 :=
  if pair.1 ≤ 65535 then .Some pair.1 else .None

private theorem port_loop_exact (src : Array UInt8) (parsed : Url) (width : Nat)
    (i value : UInt32) (fuel : Nat) (endAt : i.toNat + width = parsed.port.end_.toNat)
    (digits : ∀ j, i.toNat ≤ j → j < parsed.port.end_.toNat →
      48 ≤ (src.getD j 0).toNat ∧ (src.getD j 0).toNat ≤ 57)
    (enough : width < fuel) :
    (url_port_number.loop1 src parsed value i fuel).map report =
      some (portResult (decimalValue src i.toNat width value.toNat)) := by
  induction width generalizing i value fuel with
  | zero =>
    have eq : i = parsed.port.end_ := UInt32.toNat_inj.mp (by omega)
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    simp [url_port_number.loop1, eq, report, decimalValue, portResult, UInt32.le_iff_toNat_le]
  | succ w ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have lt : i < parsed.port.end_ := UInt32.lt_iff_toNat_lt.mpr (by omega)
    by_cases fit : value ≤ 65535
    · have vr : value.toNat ≤ 65535 := UInt32.le_iff_toNat_le.mp fit
      obtain ⟨lo, hi⟩ := digits i.toNat (by omega) (by omega)
      have bv : (48 : UInt8) ≤ src.getD i.toNat 0 := UInt8.le_iff_toNat_le.mpr lo
      have step : (value * 10 + ((src.getD i.toNat 0) - 48).toUInt32).toNat =
          value.toNat * 10 + ((src.getD i.toNat 0).toNat - 48) := by
        rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32,
          UInt8.toNat_sub_of_le _ _ bv]
        simp only [UInt32.reduceToNat, UInt8.reduceToNat]
        rw [Nat.mod_eq_of_lt (show value.toNat * 10 < 2^32 by omega), Nat.mod_eq_of_lt (by omega)]
      have inc : (i + 1).toNat = i.toNat + 1 := by
        have lim := parsed.port.end_.toNat_lt
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
      rw [url_port_number.loop1]
      simp only [decide_eq_true lt, decide_eq_true fit, Bool.and_self, if_true]
      rw [ih _ _ f (by omega) (fun j hj he => digits j (by omega) he) (by omega), inc, step, decimalValue]
    · have big : 65535 < value.toNat := by
        rw [UInt32.le_iff_toNat_le] at fit; exact Nat.lt_of_not_ge fit
      have tooBig := decimal_mono src i.toNat (w+1) value.toNat
      simp [url_port_number.loop1, fit, report, portResult, show ¬decimalValue src i.toNat (w+1) value.toNat ≤ 65535 by omega]

/-- On a present, nonempty port of ASCII digits, conversion agrees
with the mathematical decimal value, including leading zeros and overflow. -/
theorem numeric_port_exact (src : Array UInt8) (parsed : Url) (fuel : Nat)
    (present : parsed.port.present = true) (nonempty : parsed.port.start < parsed.port.end_)
    (digits : ∀ j, parsed.port.start.toNat ≤ j → j < parsed.port.end_.toNat →
      48 ≤ (src.getD j 0).toNat ∧ (src.getD j 0).toNat ≤ 57)
    (enough : parsed.port.end_.toNat - parsed.port.start.toNat < fuel) :
    url_port_number src parsed fuel = some (portResult
      (decimalValue src parsed.port.start.toNat (parsed.port.end_.toNat - parsed.port.start.toNat) 0)) := by
  have hlt := UInt32.lt_iff_toNat_lt.mp nonempty
  have dif : parsed.port.end_ ≠ parsed.port.start := Ne.symm (UInt32.ne_of_lt nonempty)
  have h := port_loop_exact src parsed _ parsed.port.start 0 fuel (by omega) digits enough
  cases hr : url_port_number.loop1 src parsed 0 parsed.port.start fuel with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨v, i⟩ := p
    simpa [url_port_number, present, dif, hr, report] using h

theorem absent_or_empty_port (src : Array UInt8) (parsed : Url) (fuel : Nat)
    (h : parsed.port.present = false ∨ parsed.port.start = parsed.port.end_) :
    url_port_number src parsed fuel = some .None := by
  rcases h with h | h <;> simp [url_port_number, h]

/-- Every reported resolution error leaves the caller's entire buffer intact,
including errors from parsing either input and a relative base URI. -/
theorem resolve_error_atomic (dst base ref after : Array UInt8) (fuel : Nat) (err : UrlError)
    (failed : url_resolve dst base ref fuel = some (.Err err, after)) : after = dst := by
  unfold url_resolve at failed
  split at failed
  · simpa using (congrArg (Option.map Prod.snd) failed).symm
  · cases hb : url_parse base fuel with
    | none => simp [url_resolve_checked, hb] at failed
    | some outcome =>
      cases outcome with
      | Err e => simp [url_resolve_checked, hb] at failed; exact failed.2.symm
      | Ok b =>
        cases hs : b.scheme.present with
        | false => simp [url_resolve_checked, hb, hs] at failed; exact failed.2.symm
        | true =>
          cases hr : url_parse ref fuel with
          | none => simp [url_resolve_checked, url_resolve_with_base, hb, hs, hr] at failed
          | some parsed =>
            cases parsed with
            | Err e =>
              simp [url_resolve_checked, url_resolve_with_base, hb, hs, hr] at failed
              exact failed.2.symm
            | Ok r =>
              cases hw : url_resolve_parsed dst base b ref r fuel <;>
                simp [url_resolve_checked, url_resolve_with_base, hb, hs, hr, hw] at failed

end Oak.Stdlib.Url
