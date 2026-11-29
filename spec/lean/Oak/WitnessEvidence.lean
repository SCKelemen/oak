import Oak.WitnessEvidenceExtracted

set_option autoImplicit false
namespace Oak.WitnessEvidence

/-- A generated driver returns zero on success and stops at its first failing row. -/
def firstFailure : List Bool → Nat
  | [] => 0
  | false :: _ => 1
  | true :: rest =>
    match firstFailure rest with
    | 0 => 0
    | n + 1 => n + 2

theorem firstFailure_le_length (rows : List Bool) : firstFailure rows ≤ rows.length := by
  induction rows with
  | nil => simp [firstFailure]
  | cons v rest ih =>
    cases v with
    | false => simp [firstFailure]
    | true =>
      cases h : firstFailure rest with
      | zero => simp [firstFailure, h]
      | succ n => simp [firstFailure, h]; omega

/-- POSIX's 8-bit normal exit value preserves every code a bounded batch can return. -/
theorem exit_is_exact (rows : List Bool) (batch : rows.length ≤ 255) :
    (UInt8.ofNat (firstFailure rows)).toNat = firstFailure rows := by
  have h := firstFailure_le_length rows
  simp [Nat.mod_eq_of_lt (show firstFailure rows < 256 by omega)]

theorem prefix_passed (rows : List Bool) (i : Nat) (valid : i < rows.length)
    (reached : firstFailure rows = 0 ∨ i + 1 < firstFailure rows) :
    rows[i]? = some true := by
  induction rows generalizing i with
  | nil => simp at valid
  | cons v rest ih =>
    cases v with
    | false => simp [firstFailure] at reached
    | true =>
      cases i with
      | zero => simp
      | succ k =>
        simp only [List.getElem?_cons_succ]
        apply ih k (by simpa using valid)
        cases h : firstFailure rest with
        | zero => exact Or.inl rfl
        | succ n =>
          right
          simp [firstFailure, h] at reached
          omega

theorem failure_is_false (rows : List Bool) (i : Nat) (atFailure : firstFailure rows = i + 1) :
    rows[i]? = some false := by
  induction rows generalizing i with
  | nil => simp [firstFailure] at atFailure
  | cons v rest ih =>
    cases v with
    | false =>
      have hi : i = 0 := by simpa [firstFailure] using atFailure.symm
      simp [hi]
    | true =>
      cases h : firstFailure rest with
      | zero => simp [firstFailure, h] at atFailure
      | succ n =>
        have hi : i = n + 1 := by simp [firstFailure, h] at atFailure; omega
        subst i
        simpa using ih n h

/-- The extracted classifier marks exactly the first failing case and the executed prefix. -/
theorem classifier_passes (i exit : UInt32) (fuel : Nat) (pos : i ≠ 0) :
    witness_result i exit fuel = some WIT_PASSED ↔ exit = 0 ∨ i < exit := by
  by_cases eq : i = exit
  · subst exit
    simp [witness_result, WIT_PASSED, WIT_FAILED, pos]
  · by_cases z : exit = 0 <;> by_cases lt : i < exit <;>
      simp_all [witness_result, WIT_PASSED, WIT_UNREACHED]

theorem classifier_fails (i exit : UInt32) (fuel : Nat) :
    witness_result i exit fuel = some WIT_FAILED ↔ i = exit := by
  by_cases eq : i = exit
  · simp [witness_result, eq]
  · by_cases z : exit = 0 <;> by_cases lt : i < exit <;>
      simp [witness_result, WIT_PASSED, WIT_FAILED, WIT_UNREACHED, eq, z, lt]


/-- The source-extracted witness rule can certify only a row that actually ran
    and returned true under the generated driver's first-failure contract. -/
theorem extracted_pass_is_true (rows : List Bool) (i fuel : Nat)
    (batch : rows.length ≤ 255) (valid : i < rows.length)
    (reported : witness_result (UInt32.ofNat (i + 1))
      (UInt32.ofNat (firstFailure rows)) fuel = some WIT_PASSED) :
    rows[i]? = some true := by
  have limit := firstFailure_le_length rows
  have hi : (UInt32.ofNat (i + 1)).toNat = i + 1 := by
    simp [Nat.mod_eq_of_lt (show i + 1 < 4294967296 by omega)]
  have he : (UInt32.ofNat (firstFailure rows)).toNat = firstFailure rows := by
    simp [Nat.mod_eq_of_lt (show firstFailure rows < 4294967296 by omega)]
  have positive : UInt32.ofNat (i + 1) ≠ 0 := by
    intro h
    rw [h] at hi
    simp at hi
  apply prefix_passed rows i valid
  rcases (classifier_passes _ _ fuel positive).mp reported with zero | before
  · left
    rw [zero] at he
    simpa using he.symm
  · right
    exact hi ▸ he ▸ UInt32.lt_iff_toNat_lt.mp before

/-- A source-extracted refutation points to the row at which the driver stopped. -/
theorem extracted_failure_is_false (rows : List Bool) (i fuel : Nat)
    (batch : rows.length ≤ 255) (valid : i < rows.length)
    (reported : witness_result (UInt32.ofNat (i + 1))
      (UInt32.ofNat (firstFailure rows)) fuel = some WIT_FAILED) :
    rows[i]? = some false := by
  have limit := firstFailure_le_length rows
  have eq := congrArg UInt32.toNat ((classifier_fails _ _ fuel).mp reported)
  have hi : i + 1 < 4294967296 := by omega
  have he : firstFailure rows < 4294967296 := by omega
  apply failure_is_false
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt he] using eq.symm

end Oak.WitnessEvidence
