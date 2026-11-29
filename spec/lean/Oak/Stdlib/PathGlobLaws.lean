import Oak.Stdlib.PathExtracted
import Oak.Stdlib.BytesLaws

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

private theorem lastSlash_none (src : Array UInt8) (n : Nat)
    (h : lastSlash? src n = none) : ∀ j, j < n → src.getD j 0 ≠ 47 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases slash : src.getD n 0 = 47
    · simp [lastSlash?, slash] at h
    · rw [lastSlash?, if_neg slash] at h
      intro j hj
      by_cases eq : j = n
      · simpa [eq] using slash
      · exact ih h j (by omega)

private theorem short_scan (src : Array UInt8) (n fuel : Nat)
    (fits : n < 2^32) (enough : n < fuel) :
    path_file_start.loop1 src n.toUInt32 fuel =
      some (((lastSlash? src n).map Nat.succ).getD 0).toUInt32 := by
  induction n generalizing fuel with
  | zero => cases fuel <;> first | omega | rfl
  | succ n ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have small : n < 2^32 := by omega
    have pos : 0 < (n+1).toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt]; simp [Nat.mod_eq_of_lt fits]
    rw [path_file_start.loop1]
    simp only [decide_eq_true pos, Bool.true_and]
    by_cases slash : src.getD n 0 = 47
    · simp at slash
      simp [Nat.mod_eq_of_lt small, slash, lastSlash?]
    · simp at slash
      simpa [Nat.mod_eq_of_lt small, slash, lastSlash?] using ih f small (by omega)

-- Each extracted package has its own Option_u32. Relate the shared SIMD
-- and scalar loops before interpreting the result as a path boundary.
private theorem long_search_eq (src : Array UInt8) (fuel : Nat)
    (long : ¬ src.size.toUInt32 < 32) :
    path_file_start src fuel = (Bytes.find_last src 47 fuel).map
      (fun r => match r with | .None => 0 | .Some i => i+1) := by
  have blocks (e : UInt32) (f : Nat) :
      find_last.loop1 src e (Oak.Simd.Bytes16.splat 47) f =
      Bytes.find_last.loop1 src e (Oak.Simd.Bytes16.splat 47) f := by
    induction f generalizing e with
    | zero => rfl
    | succ f ih => simp only [find_last.loop1, Bytes.find_last.loop1]; split <;> simp [ih]
  have tail (e : UInt32) (f : Nat) :
      find_last.loop2 src 47 e f = Bytes.find_last.loop2 src 47 e f := by
    induction f generalizing e with
    | zero => rfl
    | succ f ih => simp only [find_last.loop2, Bytes.find_last.loop2]; split <;> simp [ih]
  simp only [path_file_start, decide_eq_false long, Bool.false_eq_true, if_false,
    find_last, Bytes.find_last, blocks, tail]
  cases Bytes.find_last.loop1 src src.size.toUInt32 (Oak.Simd.Bytes16.splat 47) fuel with
  | none => rfl
  | some e =>
    cases ht : Bytes.find_last.loop2 src 47 e fuel with
    | none => simp [ht]
    | some i => by_cases h : i = 0 <;> simp [ht, h]

private theorem file_start_rightmost (src : Array UInt8) (fuel : Nat)
    (size : src.size < 2^32) (enough : src.size < fuel) :
    path_file_start src fuel = some (((lastSlash? src src.size).map Nat.succ).getD 0).toUInt32 := by
  by_cases short : src.size.toUInt32 < 32
  · simp [path_file_start, short, short_scan src src.size fuel size enough]
  rw [long_search_eq src fuel short]
  cases hs : lastSlash? src src.size with
  | none =>
    have scan := Bytes.find_last_at_stop src 47 0 fuel size (by omega) (Or.inl rfl)
      (fun j _ hj => lastSlash_none _ _ hs j hj) enough
    simp [scan]
  | some k =>
    obtain ⟨hk, hit, suffix⟩ := (lastSlash_spec _ _ _).mp hs
    have scan := Bytes.find_last_at_stop src 47 (k+1) fuel size (by omega) (Or.inr (by simpa using hit))
      (fun j lo hi => suffix j lo hi) enough
    simp [scan]

/-- Split partitions the source immediately after the rightmost slash, or at zero. -/
theorem split_rightmost (src : Array UInt8) (fuel : Nat) (size : src.size < 2^32)
    (enough : src.size < fuel) :
    path_split src fuel =
      let cut := ((lastSlash? src src.size).map Nat.succ).getD 0
      some ⟨⟨0, cut.toUInt32⟩, ⟨cut.toUInt32, src.size.toUInt32⟩⟩ := by
  simp [path_split, path_range, file_start_rightmost src fuel size enough]

/-- Length of the prefix left after stripping all trailing slashes. -/
def trimmedLength (src : Array UInt8) : Nat → Nat
  | 0 => 0
  | n+1 => if src.getD n 0 = 47 then trimmedLength src n else n+1

private theorem trimmed_le (src : Array UInt8) (n : Nat) : trimmedLength src n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => unfold trimmedLength; split <;> omega

private theorem trim_loop (src : Array UInt8) (n fuel : Nat)
    (fits : n < 2^32) (enough : n < fuel) :
    path_base.loop1 src n.toUInt32 fuel = some (trimmedLength src n).toUInt32 := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have small : n < 2^32 := by omega
    have pos : 0 < (n+1).toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt]; simp [Nat.mod_eq_of_lt fits]
    rw [path_base.loop1]
    simp only [decide_eq_true pos, Bool.true_and]
    by_cases slash : src.getD n 0 = 47
    · obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
      simp at slash
      simpa [Nat.mod_eq_of_lt small, slash, trimmedLength] using ih small f' (by omega)
    · simp at slash
      simp [Nat.mod_eq_of_lt small, slash, trimmedLength]

/-- The base is the final component of the trimmed prefix. Empty input
returns an empty range, and an all-slash input selects its first byte. -/
theorem base_rightmost (src : Array UInt8) (fuel : Nat) (size : src.size < 2^32)
    (enough : src.size < fuel) :
    path_base src fuel =
      let n := trimmedLength src src.size
      let pre := src.extract 0 n
      some (if n = 0 then ⟨0, if src.size = 0 then 0 else 1⟩
        else ⟨(((lastSlash? pre pre.size).map Nat.succ).getD 0).toUInt32, n.toUInt32⟩) := by
  let n := trimmedLength src src.size
  have bound : n ≤ src.size := trimmed_le _ _
  have repr : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega)
  have trim : path_base.loop1 src src.size.toUInt32 fuel = some n.toUInt32 :=
    trim_loop _ _ _ size enough
  have z : n.toUInt32 = 0 ↔ n = 0 := by rw [← UInt32.toNat_inj, repr]; rfl
  have pos : 0 < src.size.toUInt32 ↔ src.size ≠ 0 := by
    rw [UInt32.lt_iff_toNat_lt, show src.size.toUInt32.toNat = src.size from Nat.mod_eq_of_lt size]
    change 0 < src.size ↔ src.size ≠ 0
    omega
  change path_base src fuel = some (if n = 0 then _ else _)
  simp only [path_base, trim]
  by_cases empty : n = 0
  · by_cases input : src.size = 0 <;> simp [path_range, empty, pos, input]
  · have pre : (src.extract 0 n).size = n := by simp [Nat.min_eq_left bound]
    have search := file_start_rightmost (src.extract 0 n) fuel (by omega) (by omega)
    simp [path_range, z, empty, repr, search] <;> exact ⟨rfl, rfl⟩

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
