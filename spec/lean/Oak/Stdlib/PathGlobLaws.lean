import Oak.Stdlib.PathExtracted

namespace Oak.Stdlib.Path

/-- Rightmost slash in the first n bytes, or none for a slash-free prefix. -/
def lastSlash? (src : Array UInt8) : Nat → Option Nat
  | 0 => none
  | n + 1 => if src.getD n 0 = 47 then some n else lastSlash? src n

theorem lastSlash_spec (src : Array UInt8) (n k : Nat) :
    lastSlash? src n = some k ↔ k < n ∧ src.getD k 0 = 47 ∧
      ∀ j, k < j → j < n → src.getD j 0 ≠ 47 := by
  induction n with
  | zero => simp [lastSlash?]
  | succ n ih =>
    unfold lastSlash?
    by_cases slash : src.getD n 0 = 47
    · rw [if_pos slash]
      constructor
      · intro h
        cases h
        exact ⟨by omega, slash, fun j hj he => by omega⟩
      · rintro ⟨hk, _, tail⟩
        have bound : ¬ k < n := fun h => tail n h (by omega) slash
        rw [show k = n by omega]
    · rw [if_neg slash, ih]
      constructor
      · rintro ⟨hk, head, tail⟩
        refine ⟨by omega, head, ?_⟩
        intro j hj he
        by_cases eq : j = n
        · simpa [eq] using slash
        · exact tail j hj (by omega)
      · rintro ⟨hk, head, tail⟩
        have ne : k ≠ n := fun eq => slash (eq ▸ head)
        exact ⟨by omega, head, fun j hj he => tail j hj (by omega)⟩

private def scanResult : Option Nat → UInt32 × UInt32
  | none => (0, 4294967295)
  | some k => (k.toUInt32, k.toUInt32)

private theorem lastSlash_scan (src : Array UInt8) (n fuel : Nat)
    (size : n < 2^32) (enough : n < fuel) :
    path_last_slash.loop1 src n.toUInt32 4294967295 fuel = some (scanResult (lastSlash? src n)) := by
  induction n generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | succ n ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have small : n < 2^32 := by omega
    have pos : 0 < (n+1).toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt]; simp [Nat.mod_eq_of_lt size]
    rw [path_last_slash.loop1]
    simp only [decide_eq_true pos, BEq.rfl, Bool.and_self, if_true]
    by_cases slash : src.getD n 0 = 47
    · have notSentinel : n.toUInt32 ≠ (4294967295 : UInt32) := by
        intro e
        have he := congrArg UInt32.toNat e
        simp [Nat.mod_eq_of_lt small] at he
        omega
      obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
      simp at slash
      simp at notSentinel
      simp [Nat.mod_eq_of_lt small, slash, lastSlash?, scanResult,
        path_last_slash.loop1, notSentinel]
    · simp at slash
      simpa [Nat.mod_eq_of_lt small, slash, lastSlash?] using ih f small (by omega)

/-- With one guard evaluation per byte plus the final guard, split succeeds
at the byte immediately following the rightmost slash, or at zero. -/
theorem split_rightmost (src : Array UInt8) (fuel : Nat) (size : src.size < 2^32)
    (enough : src.size < fuel) :
    path_split src fuel =
      let cut := ((lastSlash? src src.size).map Nat.succ).getD 0
      some ⟨⟨0, cut.toUInt32⟩, ⟨cut.toUInt32, src.size.toUInt32⟩⟩ := by
  have scan := lastSlash_scan src src.size fuel size enough
  cases hs : lastSlash? src src.size with
  | none => simp [path_split, path_last_slash, path_range, hs, scanResult] at scan ⊢; simp [scan]
  | some k =>
    have lt := ((lastSlash_spec _ _ _).mp hs).1
    have notSentinel : k.toUInt32 ≠ (4294967295 : UInt32) := by
      intro e
      have he := congrArg UInt32.toNat e
      simp [Nat.mod_eq_of_lt (show k < 2^32 by omega)] at he
      omega
    simp [hs, scanResult] at scan
    simp [path_split, path_last_slash, path_range, scan, notSentinel]

/-- A bare recursive wildcard accepts every name, including empty components. -/
theorem globstar_matches_all (name : Array UInt8) (fuel : Nat) :
    path_match_glob #[42, 42] name (fuel + 2) = some (.Ok true) := by rfl

/-- A recursive wildcard consists of exactly two asterisks followed by a
component boundary. The specification uses unbounded index arithmetic. -/
theorem globstar_component (pattern : Array UInt8) (p : UInt32) (fuel : Nat)
    (size : pattern.size < 2^32) :
    path_is_double_star pattern p fuel = some (decide (
      p.toNat + 2 ≤ pattern.size ∧ pattern.getD p.toNat 0 = 42 ∧
      pattern.getD (p.toNat + 1) 0 = 42 ∧
      (p.toNat + 2 = pattern.size ∨ pattern.getD (p.toNat + 2) 0 = 47))) := by
  have pn : pattern.size.toUInt32.toNat = pattern.size := by simp [Nat.mod_eq_of_lt size]
  by_cases inside : p ≤ pattern.size.toUInt32
  · have rem := UInt32.toNat_sub_of_le _ _ inside
    by_cases room : 2 ≤ pattern.size.toUInt32 - p
    · have hn := UInt32.le_iff_toNat_le.mp room
      change 2 ≤ (pattern.size.toUInt32 - p).toNat at hn
      have addFits : p.toNat + 2 ≤ pattern.size := by omega
      have inc : (p+1).toNat = p.toNat+1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
      have inc2 : (p+2).toNat = p.toNat+2 := by
        rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]
      have endEq : pattern.size.toUInt32 - p = 2 ↔ p.toNat+2 = pattern.size := by
        rw [← UInt32.toNat_inj, show (2 : UInt32).toNat = 2 by decide]; omega
      simp at endEq
      simp [path_is_double_star, inside, room, addFits, inc, inc2, Bool.beq_eq_decide_eq, endEq,
        Bool.and_assoc]
    · have hn : ¬2 ≤ (pattern.size.toUInt32 - p).toNat := fun h => room (UInt32.le_iff_toNat_le.mpr h)
      have h : ¬p.toNat + 2 ≤ pattern.size := by omega
      simp [path_is_double_star, inside, room, h]
  · have hn : ¬p.toNat ≤ pattern.size := fun h => inside (UInt32.le_iff_toNat_le.mpr (by omega))
    have h : ¬p.toNat + 2 ≤ pattern.size := by omega
    simp [path_is_double_star, inside, h]

/-- Whenever matching has reached a final ** component, the remaining name
and any earlier backtracking position can no longer change the answer. -/
theorem terminal_globstar (pattern name : Array UInt8) (p s backP backS : UInt32)
    (back : Bool) (fuel : Nat) (size : pattern.size < 2^32)
    (last : p.toNat + 2 = pattern.size)
    (stars : pattern.getD p.toNat 0 = 42 ∧ pattern.getD (p.toNat + 1) 0 = 42) :
    path_match_glob_code.loop1 pattern name pattern.size.toUInt32 name.size.toUInt32
      p s backP backS back 3 (fuel + 2) = some (p, s, backP, backS, back, 1) := by
  have pn : pattern.size.toUInt32.toNat = pattern.size := by simp [Nat.mod_eq_of_lt size]
  have atEnd : p ≤ pattern.size.toUInt32 := UInt32.le_iff_toNat_le.mpr (by omega)
  have rem : pattern.size.toUInt32 - p = 2 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le _ _ atEnd, show (2 : UInt32).toNat = 2 by decide]; omega
  have isStar (f : Nat) : path_is_double_star pattern p f = some true := by
    rw [globstar_component _ _ _ size]
    exact congrArg some (decide_eq_true ⟨by omega, stars.1, stars.2, Or.inl last⟩)
  simp [path_match_glob_code.loop1, atEnd, isStar, rem]

end Oak.Stdlib.Path
