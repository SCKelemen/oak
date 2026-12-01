import Oak.AArch64ConditionProvenance

/-! ARM64 unsigned branches against zero in the Oak condition lane.
A checked object word follows the source guard at either polarity. Register and
NZCV contents are preserved, and the branch displacement is interpreted at its
own PC. The input is the W/X value of the already evaluated left operand. -/

namespace Oak.AArch64ZeroBranch

open Oak.AArch64ConditionalBranch (Kind)
open Oak.AArch64BranchExecution
open Oak.AArch64ConditionProvenance (Width operand predicate)

def branchKind : Width → Bool → Kind
  | .w32, false => .cbz32
  | .w32, true => .cbnz32
  | .x64, false => .cbz64
  | .x64, true => .cbnz64

def sourceCondition {n : Nat} (greater : Bool) (x : BitVec n) : Bool :=
  predicate (if greater then .ugt else .ule) x 0

private theorem positive_iff_nonzero {n : Nat} (x : BitVec n) :
    (0#n).ult x = !(x == 0) := by
  by_cases h : x = 0
  · simp [h, BitVec.ult]
  · have hn : x.toNat ≠ 0 := fun eq => h (BitVec.eq_of_toNat_eq eq)
    simpa [BitVec.ult, Nat.pos_of_ne_zero hn] using h

theorem taken_condition (w : Width) (greater whenTrue : Bool) (r : BitVec 5) (s : State) :
    taken (branchKind w (greater == whenTrue)) r s.flags s.regs =
      (sourceCondition greater (operand w s.regs r) == whenTrue) := by
  cases w <;> cases greater <;> cases whenTrue <;>
    simp [taken, branchKind, operand, Width.bits, sourceCondition, predicate, positive_iff_nonzero] <;> rfl

/-- Check the encoded width, register, polarity and target, then execute the word. -/
theorem checked_step (w : Width) (greater whenTrue : Bool) (r : BitVec 5) (imm : BitVec 19)
    (word : BitVec 32)
    (checked : decodeBranch word = some ⟨branchKind w (greater == whenTrue), r, imm⟩) (s : State) :
    step word s = some ⟨sourceCondition greater (operand w s.regs r) == whenTrue,
      { s with pc := if sourceCondition greater (operand w s.regs r) == whenTrue
                     then s.pc + offset imm else s.pc + 4 }⟩ := by
  simp only [step, checked, Option.map_some, execute, taken_condition]

end Oak.AArch64ZeroBranch
