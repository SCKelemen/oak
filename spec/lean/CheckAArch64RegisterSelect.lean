import Oak.AArch64RegisterSelect

open Oak.AArch64RegisterSelect
open Oak.AArch64BranchExecution (State readX)
open Oak.AArch64ConditionProvenance (operand)

-- CMP X0,X1; CSEL X1,X1,X0,GE reads the previous X1 before writing it.
example (s : State) :
    (execute 0xeb01001f 0x9a80a021 s).map (fun out => readX out.regs 1) =
      some (extremum true true (operand .x64 s.regs 0) (operand .x64 s.regs 1)) := by
  exact checked_extremum .x64 .ge true true 1 0 1 _ _ (by decide) s

-- Equal source registers also alias Wd. The X destination has zero high bits.
example (s : State) :
    (execute 0x6b02005f 0x1a828042 s).map (fun out => readX out.regs 2) =
      some (((readX s.regs 2).truncate 32).zeroExtend 64) := by
  simpa [extremum, operand, Oak.AArch64ConditionProvenance.Width.bits] using
    checked_extremum .w32 .gt false false 2 2 2 0x6b02005f 0x1a828042 (by decide) s

-- Refuse the wrong signedness, swapped source order, W/X mismatch, and CSINC.
example : checkPair .x64 .uge true 1 0 1 0xeb01001f 0x9a80a021 = false := by decide
example : checkPair .x64 .sge false 1 0 1 0xeb01001f 0x9a80a021 = false := by decide
example : checkPair .w32 .sge true 1 0 1 0x6b01001f 0x9a80a021 = false := by decide
example : decodeSelect 0x1a828442 = none := by decide
example : checkPair .w32 .ugt false 31 2 2 0x6b02005f 0x1a82805f = false := by decide

/-- info: 'Oak.AArch64RegisterSelect.checked_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_pair
/-- info: 'Oak.AArch64RegisterSelect.checked_extremum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_extremum
