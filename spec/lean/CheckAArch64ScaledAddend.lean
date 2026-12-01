import Oak.AArch64ScaledAddend

open Oak.AArch64ScaledAddend
open Oak.AArch64SpillMemory (State writeReg)
open Oak.AArch64ConditionProvenance (Width operand)
open Oak.AArch64BranchExecution (readX)

-- ADD WZR, WZR, WZR, LSL #4 discards the result. The preserved core includes
-- an arbitrary value in the storage backing slot 31, arbitrary NZCV, and PC wrap.
example (s : State) : step 0x0b1f13ff s = some { s with core := { s.core with pc := s.core.pc + 4 } } := by
  rw [checked ⟨.w32, false, 31, 31, 31, 4⟩ _ (by decide)]
  rfl

-- ADD W2, WZR, W2, LSL #4 reads the old W2 then zero-extends its 32-bit result.
example (s : State) : (step 0x0b0213e2 s).map (fun out => out.core.regs 2) =
    some (((s.core.regs 2).truncate 32 * 16#32).zeroExtend 64) := by
  rw [checked ⟨.w32, false, 2, 31, 2, 4⟩ _ (by decide)]
  simp [expected, operand, Width.bits, readX, writeReg, BitVec.twoPow]
  exact congrArg (BitVec.setWidth 64) (BitVec.zero_add ((s.core.regs 2).truncate 32 * 16#32))

-- ADD (immediate), ADD (extended register), ADDS, LSR, ASR, reserved shift,
-- and the invalid W-width shift by 32 must never certify this instruction.
example : [0x11001020, 0x0b220020, 0x2b021020, 0x0b421020, 0x0b821020, 0x0bc21020,
    0x0b028020].all (fun w => (decode w).isNone) = true := by decide
example : decode 0xcb02fc20 = some ⟨.x64, true, 0, 1, 2, 63⟩ := by decide
example : decode 0xcb02fc20 ≠ some ⟨.x64, false, 0, 1, 2, 63⟩ := by decide
example : decode 0xcb02fc20 ≠ some ⟨.x64, true, 0, 2, 1, 63⟩ := by decide
example : decode 0xcb02fc20 ≠ some ⟨.x64, true, 0, 1, 2, 62⟩ := by decide
example : decode 0x0b027c20 = some ⟨.w32, false, 0, 1, 2, 31⟩ := by decide

/-- info: 'Oak.AArch64ScaledAddend.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked
