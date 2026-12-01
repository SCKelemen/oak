import Oak.AArch64ConditionProvenance
import Oak.AArch64SpillMemory
import Oak.StrengthReduction

/-! No-fault execution of ADD/SUB (shifted register), LSL, without flag updates.
The decoder consumes a fetched machine word. The state models the PC, NZCV,
general registers, SP and memory. Fetch and exceptions are outside this model. -/
namespace Oak.AArch64ScaledAddend

open Oak.AArch64ConditionProvenance (Width operand)
open Oak.AArch64SpillMemory (State writeReg)

structure Fields where
  width : Width
  sub : Bool
  rd : BitVec 5
  rn : BitVec 5
  rm : BitVec 5
  shift : BitVec 6
  deriving DecidableEq, Repr

def decode (word : BitVec 32) : Option Fields := do
  -- With sf and op free, bits 29..21 specify S=0, 01011, shift=LSL, bit 21=0.
  guard (word &&& 0x3fe00000#32 == 0x0b000000#32)
  let width := if word.getLsbD 31 then Width.x64 else Width.w32
  let shift := word.extractLsb' 10 6
  guard (shift.toNat < width.bits)
  return ⟨width, word.getLsbD 30, word.extractLsb' 0 5, word.extractLsb' 5 5,
    word.extractLsb' 16 5, shift⟩

def step (word : BitVec 32) (s : State) : Option State := do
  let f ← decode word
  let a := operand f.width s.core.regs f.rn
  let b := operand f.width s.core.regs f.rm <<< f.shift.toNat
  let result := if f.sub then (Oak.ArmASL.AddWithCarry a (~~~b) true).1
                else (Oak.ArmASL.AddWithCarry a b false).1
  return { s with core := { s.core with
    pc := s.core.pc + 4
    regs := writeReg s.core.regs f.rd (result.zeroExtend 64) } }

/-- Oak computes the product at the checked width and then adds/subtracts it.
Both inputs use architectural zero-register reads, including when a source
aliases the destination. W writes zero-extend and a write to ZR is discarded. -/
def expected (f : Fields) (s : State) : State :=
  let a := operand f.width s.core.regs f.rn
  let product := operand f.width s.core.regs f.rm * BitVec.twoPow f.width.bits f.shift.toNat
  let result := if f.sub then a - product else a + product
  { s with core := { s.core with
    pc := s.core.pc + 4
    regs := writeReg s.core.regs f.rd (result.zeroExtend 64) } }

/-- A concrete instruction certificate checks all decoded fields and establishes
the entire post-state for every input state. -/
theorem checked (f : Fields) (word : BitVec 32) (h : decode word = some f) (s : State) :
    step word s = some (expected f s) := by
  rcases f with ⟨width, sub, rd, rn, rm, k⟩
  have law := Oak.StrengthReduction.scaled_add_sub
    (operand width s.core.regs rn) (operand width s.core.regs rm) k.toNat
  cases sub
  · simp [step, h, expected, Oak.ArmASL.AddWithCarry_add_result, law.1]
  · simp [step, h, expected, Oak.ArmASL.AddWithCarry_sub_result, law.2]

end Oak.AArch64ScaledAddend
