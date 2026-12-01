import Oak.BDDUniqueARM64Entry
import Lean

open Oak.BDDUnique.ARM64Entry
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)

private def regs : Registers := fun q =>
  if q=0 then 0x3000 else if q=1 then 0x5000 else if q=2 then 0xfeed000000000022
  else if q=4 then 0xdeadbeef87654321 else if q=5 then 0x1234567887654321
  else if q=30 then 0x8000 else 0x123456789abcde00 + q.toNat
private def dirty : Memory := fun _ => 0xa5
private structure Returned where
  edge : BitVec 64
  sp : Nat
  target : BitVec 64
  saved19 : BitVec 64
  saved27 : BitVec 64
  first : BitVec 8
  last : BitVec 8
  padding : BitVec 8
  arena : BitVec 8
  deriving DecidableEq
private def result (code : Array (BitVec 32)) (sp := 0x2050) : Option Returned :=
  (run code 0x4000 22 ⟨regs,sp,dirty,0⟩).map fun out =>
    ⟨out.regs 0#5,out.sp,0x4000+out.pc,out.regs 19#5,out.regs 27#5,out.mem 0x2000,
     out.mem 0x2040,out.mem 0x2048,out.mem 0x5000⟩

-- The two arguments have equal low words and different high words. The
-- caller's saved registers are distinct and the stack/arena start dirty.
example : result image = some ⟨0x87654321,0x2050,0x8000,regs 19,regs 27,19,27,0xa5,0xa5⟩ := by decide +kernel

-- Move just the X27 save to the padding; the unmodified reload now reads
-- dirty bytes and the padding contains the spill. Replacing RET X30 with
-- the valid RET X19 changes the actual return target.
example : result (image.set! 5 0xf90027fb) = some
    ⟨0x87654321,0x2050,0x8000,regs 19,0xa5a5a5a5a5a5a5a5,19,0xa5,27,0xa5⟩ ∧
    result (image.set! 142 0xd65f0260) = some
    ⟨0x87654321,0x2050,regs 19,regs 19,regs 27,19,27,0xa5,0xa5⟩ := by decide +kernel

-- Equal input, wrong compare operand. The taken B.NE enters the unequal
-- suffix at byte 60; the same runner on the unmodified object falls through.
-- For an unaligned or underflowing frame the native projection fails.
private def entered (code : Array (BitVec 32)) (r : Registers) :=
  (run code 0x4000 11 ⟨r,0x2050,dirty,0⟩).map fun out =>
    [out.pc.toNat,out.sp,(out.regs 19#5).toNat,(out.regs 20#5).toNat,(out.regs 21#5).toNat,(out.mem 0x2000).toNat]
example : entered image regs = some [48,0x2000,0x3000,0x5000,0x22,19] ∧
    entered (image.set! 10 0x6b03009f) regs = some [60,0x2000,0x3000,0x5000,0x22,19] ∧
    entered image (fun q => if q=5 then 0 else regs q) = some [60,0x2000,0x3000,0x5000,0x22,19] ∧
    (result image 0x2051).isNone ∧ (result image 64).isNone := by decide +kernel

run_cmd do
  for name in [``entry_branch,``saved_outside,``saved_represents,``equal_return,``unequal_return] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
