import Oak.Stdlib.PathExtracted

namespace Oak.Stdlib.Path

/-! Lexical path classification over arbitrary byte arrays in Oak's length
domain. The reference walks natural-number byte offsets and unbounded integer
directory depths. UTF-8 validity uses the same extracted predicate as Oak. -/

private def endOfPart (s : Array UInt8) (i : Nat) : Nat :=
  if i < s.size ∧ s.getD i 0 ≠ 47 then endOfPart s (i+1) else i
termination_by s.size - i

private theorem end_bounds (s : Array UInt8) (i : Nat) (h : i ≤ s.size) :
    i ≤ endOfPart s i ∧ endOfPart s i ≤ s.size := by
  rw [endOfPart]
  split
  · have ih := end_bounds s (i+1) (by omega)
    omega
  · omega
termination_by s.size - i

private def nextPart (s : Array UInt8) (i : Nat) : Nat :=
  let e := endOfPart s i
  if e < s.size then e+1 else e

private theorem next_bounds (s : Array UInt8) (i : Nat) (h : i < s.size) :
    i < nextPart s i ∧ nextPart s i ≤ s.size := by
  have bounds := end_bounds s i (by omega)
  simp only [nextPart]
  split <;> omega

private def partKind (s : Array UInt8) (i e : Nat) : PathElement :=
  if e - i = 0 then .Empty
  else if e - i = 1 ∧ s.getD i 0 = 46 then .Current
  else if e - i = 2 ∧ s.getD i 0 = 46 ∧ s.getD (i+1) 0 = 46 then .Parent
  else .Name

/-- Slash-delimited elements, stopping at the end of the last separator or name.
The public filesystem predicate checks a trailing separator separately. -/
def pathElements (s : Array UInt8) (i : Nat) : List PathElement :=
  if _h : i < s.size then partKind s i (endOfPart s i) :: pathElements s (nextPart s i) else []
termination_by s.size - i
decreasing_by have := next_bounds s i _h; omega

private def depthAfter (d : Int) : PathElement → Int
  | .Parent => d - 1
  | .Name => d + 1
  | _ => d

/-- Every prefix of the component walk has nonnegative directory depth. -/
def staysLocal (d : Int) : List PathElement → Bool
  | [] => decide (0 ≤ d)
  | e :: es => decide (0 ≤ d) && staysLocal (depthAfter d e) es

private theorem nat32 {n : Nat} (h : n < 2^32) : n.toUInt32.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem lt32 {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    a.toUInt32 < b.toUInt32 ↔ a < b := by
  rw [UInt32.lt_iff_toNat_lt, nat32 ha, nat32 hb]

private theorem scan_end (s : Array UInt8) (fuel i : Nat) (size : s.size < 2^32)
    (hi : i ≤ s.size) (hf : s.size - i < fuel) :
    path_component_end.loop1 s i.toUInt32 fuel = some (endOfPart s i).toUInt32 := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [path_component_end.loop1, endOfPart]
    have lt := lt32 (a := i) (by omega) size
    simp only [nat32 (show i < 2^32 by omega), Bool.and_eq_true,
      decide_eq_true_eq, lt, bne_iff_ne]
    split <;> rename_i h
    · rw [show i.toUInt32 + 1 = (i+1).toUInt32 from (UInt32.ofNat_add i 1).symm]
      exact ih (i+1) (by omega) (by omega)
    · rfl

private theorem element_eq (s : Array UInt8) (i e f : Nat) (hi : i < s.size)
    (he : i ≤ e) (hn : e ≤ s.size) (size : s.size < 2^32) :
    path_element s i.toUInt32 e.toUInt32 f = some (partKind s i e) := by
  have le : i.toUInt32 ≤ e.toUInt32 := by
    rw [UInt32.le_iff_toNat_le, nat32 (by omega), nat32 (by omega)]; exact he
  have width : (e.toUInt32 - i.toUInt32).toNat = e-i := by
    rw [UInt32.toNat_sub_of_le _ _ le, nat32 (by omega), nat32 (by omega)]
  have next : (i.toUInt32 + 1).toNat = i+1 := by
    rw [show i.toUInt32 + 1 = (i+1).toUInt32 from (UInt32.ofNat_add i 1).symm, nat32 (by omega)]
  simp only [path_element, partKind, Bool.and_eq_true, beq_iff_eq, ← UInt32.toNat_inj,
    width, nat32 (show i < 2^32 by omega), next, and_assoc]
  rfl

private theorem advance_eq (s : Array UInt8) (i : Nat) (hi : i < s.size) (size : s.size < 2^32) :
    (if (endOfPart s i).toUInt32 < s.size.toUInt32 then (endOfPart s i).toUInt32 + 1
      else (endOfPart s i).toUInt32) = (nextPart s i).toUInt32 := by
  have hb := end_bounds s i (by omega)
  simp only [nextPart, lt32 (a := endOfPart s i) (by omega) size]
  split
  · exact (UInt32.ofNat_add _ 1).symm
  · rfl

private theorem next_some (s : Array UInt8) (i : Nat) (hi : i < s.size) (size : s.size < 2^32) :
    (if (endOfPart s i).toUInt32 < s.size.toUInt32 then some ((endOfPart s i).toUInt32 + 1)
      else some (endOfPart s i).toUInt32) = some (nextPart s i).toUInt32 := by
  have eq := congrArg some (advance_eq s i hi size)
  split <;> rename_i h <;> simpa only [h, ↓reduceIte] using eq

private theorem fs_loop (s : Array UInt8) (size : s.size < 2^32) (f i : Nat) (hi : i ≤ s.size)
    (hf : s.size - i + 2 ≤ f) (ok : Bool) :
    ∃ j b, path_valid_fs_name.loop1 s s.size.toUInt32 i.toUInt32 ok f = some (j,b) ∧
      b = (ok && (pathElements s i).all (· == .Name)) := by
  induction f generalizing i ok with
  | zero => omega
  | succ f ih =>
    unfold path_valid_fs_name.loop1
    simp only [Bool.and_eq_true, decide_eq_true_eq, lt32 (a := i) (by omega) size]
    by_cases h : ok = true ∧ i < s.size
    · obtain ⟨rfl, h⟩ := h
      have bounds := end_bounds s i hi
      have adv := next_bounds s i h
      have scan := scan_end s f i size hi (by omega)
      have kind := element_eq s i (endOfPart s i) f h bounds.1 bounds.2 size
      have step := next_some s i h size
      simp only [true_and, h, if_true, path_component_end, scan, pure, bind, Option.bind,
        kind, step]
      rw [pathElements, dif_pos h, List.all_cons, Bool.true_and]
      cases k : partKind s i (endOfPart s i) <;>
        exact ih (nextPart s i) adv.2 (by omega) _
    · rw [if_neg h]
      refine ⟨_, _, rfl, ?_⟩
      cases ok with
      | false => rfl
      | true => have stop : ¬ i < s.size := by simpa using h
                rw [pathElements, dif_neg stop]; rfl

private theorem local_loop (s : Array UInt8) (size : s.size < 2^32) (f i : Nat) (hi : i ≤ s.size)
    (hf : s.size - i + 2 ≤ f) (d : Int) (lower : -1 ≤ d) (upper : d ≤ (i : Int)) :
    ∃ j z, path_is_local.loop1 s i.toUInt32 (.ofInt d) f = some (j,z) ∧
      decide ((0 : Int64) ≤ z) = staysLocal d (pathElements s i) := by
  induction f generalizing i d with
  | zero => omega
  | succ f ih =>
    have signed : (0 : Int64) ≤ .ofInt d ↔ 0 ≤ d := by
      rw [Int64.le_iff_toInt_le, Int64.toInt_ofInt_of_le (by omega) (by omega)]
      rfl
    unfold path_is_local.loop1
    simp only [Bool.and_eq_true, decide_eq_true_eq, signed, lt32 (a := i) (by omega) size]
    by_cases run : 0 ≤ d ∧ i < s.size
    · rw [if_pos run]
      have bounds := end_bounds s i hi
      have adv := next_bounds s i run.2
      have scan := scan_end s f i size hi (by omega)
      have kind := element_eq s i (endOfPart s i) f run.2 bounds.1 bounds.2 size
      simp only [path_component_end, scan, pure, bind, Option.bind, kind,
        next_some s i run.2 size]
      rw [pathElements, dif_pos run.2, staysLocal, decide_eq_true run.1, Bool.true_and]
      cases k : partKind s i (endOfPart s i) <;> simp only [depthAfter]
      · exact ih _ adv.2 (by omega) d lower (by omega)
      · exact ih _ adv.2 (by omega) d lower (by omega)
      · simpa only [Int64.ofInt_sub, show Int64.ofInt 1 = 1 by decide] using ih _ adv.2 (by omega) (d-1) (by omega) (by omega)
      · simpa only [Int64.ofInt_add, show Int64.ofInt 1 = 1 by decide] using ih _ adv.2 (by omega) (d+1) (by omega) (by omega)
    · rw [if_neg run]
      refine ⟨_, _, rfl, ?_⟩
      rw [pathElements]
      split <;> rename_i h
      · have neg : ¬ 0 ≤ d := fun pos => run ⟨pos, h⟩
        simp [staysLocal, signed, neg]
      · simp [staysLocal, signed]

/-- On slash paths, locality is equivalent to a nonempty relative name whose
component walk never takes a parent step above its starting directory. -/
theorem is_local_spec (s : Array UInt8) (f : Nat) (size : s.size < 2^32) (fuel : s.size+2 ≤ f) :
    path_is_local s f = some (decide (0 < s.size) && (s.getD 0 0 != 47) &&
      staysLocal 0 (pathElements s 0)) := by
  obtain ⟨j, z, scan, ok⟩ := local_loop s size f 0 (by omega) (by omega) 0 (by omega) (by omega)
  have zero : s.size.toUInt32 = 0 ↔ s.size = 0 := by rw [← UInt32.toNat_inj, nat32 size]; rfl
  have pos : (0 : UInt32) < s.size.toUInt32 ↔ 0 < s.size := lt32 (a := 0) (by decide) size
  by_cases empty : s.size = 0
  · simp [path_is_local, empty]
  · have nz : s.size.toUInt32 ≠ 0 := fun e => empty (zero.mp e)
    have hp := pos.mpr (by omega : 0 < s.size)
    simp only [show Nat.toUInt32 0 = 0 by decide, show Int64.ofInt 0 = 0 by decide] at scan
    simp only [path_is_local, path_is_abs, beq_iff_eq, nz, hp, decide_true,
      Bool.true_and, if_false, pure, bind, Option.bind, scan, ok,
      show 0 < s.size by omega]
    by_cases slash : s.getD 0 0 = 47
    · simp only [slash, if_true, bne_self_eq_false, Bool.false_and]
    · simp only [if_neg slash, bne_iff_ne.mpr slash, Bool.true_and]

/-- Filesystem names accept the singleton dot or a nonempty UTF-8 path made
entirely of ordinary elements, with no trailing slash. -/
theorem valid_fs_name_spec (s : Array UInt8) (f : Nat) (size : s.size < 2^32) (fuel : s.size+2 ≤ f) :
    path_valid_fs_name s f = some (
      if s.size = 0 ∨ s.getD (s.size - 1) 0 = 47 then false
      else if s.size = 1 ∧ s.getD 0 0 = 46 then true
      else (pathElements s 0).all (· == .Name) && Oak.Utf8Exec.valid s) := by
  obtain ⟨j, b, scan, ok⟩ := fs_loop s size f 0 (by omega) (by omega) true
  have zero : s.size.toUInt32 = 0 ↔ s.size = 0 := by rw [← UInt32.toNat_inj, nat32 size]; rfl
  have one : s.size.toUInt32 = 1 ↔ s.size = 1 := by rw [← UInt32.toNat_inj, nat32 size]; rfl
  by_cases empty : s.size = 0
  · simp [path_valid_fs_name, empty]
  · have pos : (1 : UInt32) ≤ s.size.toUInt32 := by rw [UInt32.le_iff_toNat_le, nat32 size]; change 1 ≤ s.size; omega
    have last : (s.size.toUInt32 - 1).toNat = s.size - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ pos, nat32 size]; rfl
    simp only [show Nat.toUInt32 0 = 0 by decide] at scan
    simp only [path_valid_fs_name, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, zero, one, last,
      scan, pure, bind, Option.bind, ok, Bool.true_and]
    split
    · rfl
    · split <;> rfl

end Oak.Stdlib.Path
