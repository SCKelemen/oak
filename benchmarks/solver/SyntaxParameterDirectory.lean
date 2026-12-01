-- Appended to the checked extraction of syn_param_total by the Go test.
namespace Oak.ParameterDirectory

private def field (sx : Array UInt32) (row col : UInt32) : UInt32 :=
  sx.getD ((SYN_HEADER + row * SYN_FUNC_WORDS) + col).toNat 0

/-- Summing every function's arity is the previous reader's specification. -/
def prefixCount (sx : Array UInt32) : Nat → UInt32
  | 0 => 0
  | k + 1 => prefixCount sx k + field sx (UInt32.ofNat k) 1

/-- Each writer appends a function's parameters at its running frontier. -/
structure Packed (sx : Array UInt32) : Prop where
  first : 0 < (sx.getD 0 0).toNat → field sx 0 0 = 0
  next : ∀ i : Nat, i + 1 < (sx.getD 0 0).toNat →
    field sx (UInt32.ofNat (i + 1)) 0 = field sx (UInt32.ofNat i) 0 + field sx (UInt32.ofNat i) 1

private theorem start_eq_prefix (sx : Array UInt32) (packed : Packed sx) (i : Nat)
    (hi : i < (sx.getD 0 0).toNat) : field sx (UInt32.ofNat i) 0 = prefixCount sx i := by
  induction i with
  | zero => exact packed.first hi
  | succ i ih =>
    rw [packed.next i hi, ih (by omega), prefixCount]

/-- At every fuel the extracted reader returns exactly the sum of all row
arities, including an empty directory or a trailing run of zero-arity rows. -/
theorem parameter_total (sx : Array UInt32) (packed : Packed sx) (fuel : Nat) :
    syn_param_total sx fuel = some (prefixCount sx (sx.getD 0 0).toNat) := by
  let n := sx.getD 0 0
  change (if n == 0 then some 0 else
    some (field sx (n - 1) 0 + field sx (n - 1) 1)) = some (prefixCount sx n.toNat)
  by_cases zero : n = 0
  · simp [zero, prefixCount]
  · have nz : n.toNat ≠ (0 : UInt32).toNat := fun h => zero (UInt32.toNat_inj.mp h)
    have positive : 0 < n.toNat := by simpa using Nat.pos_of_ne_zero nz
    let i := n.toNat - 1
    have count : n.toNat = i + 1 := by dsimp [i]; omega
    have last : n - 1 = UInt32.ofNat i := by
      apply UInt32.toNat_inj.mp
      have le : (1 : UInt32) ≤ n := UInt32.le_iff_toNat_le.mpr positive
      have bounded := n.toNat_lt
      simp [i, UInt32.toNat_sub_of_le n 1 le, Nat.mod_eq_of_lt (by omega : n.toNat - 1 < 2 ^ 32)]
    rw [if_neg (by simpa using zero), last, start_eq_prefix sx packed i (by change i < n.toNat; omega)]
    rw [count, prefixCount]

example : syn_param_total #[] 0 = some 0 := by decide +kernel

-- One parameter, then two, then a trailing zero-argument function.
private def mixed : Array UInt32 :=
  ((Array.replicate 40 (0 : UInt32)).set! 0 3 |>.set! 17 1
    |>.set! 24 1 |>.set! 25 2 |>.set! 32 3)

example : syn_param_total mixed 0 = some 3 ∧ prefixCount mixed 3 = 3 := by decide +kernel

#print axioms parameter_total
end Oak.ParameterDirectory
