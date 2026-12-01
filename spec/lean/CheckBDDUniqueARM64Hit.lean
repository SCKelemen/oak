import Oak.BDDUniqueARM64Hit
import Lean

open Oak.BDDUnique.ARM64Hit
open Oak.BDDUnique.ARM64Probe (image)
open Oak.BDDUnique.ARM64Key (State)
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)

-- Four nodes per column. Home for the complemented request (1,2,3) is 3,
-- the packed candidate points to node 2, and the stored triple is (1,3,2).
private def memory (e v lo hi : UInt32) : Memory := fun a =>
  let word : UInt32 := if a / 4 = 0x401 then 0 else if a/4 = 0x402 then 4
    else if a/4 = 0x403 then 8 else if a/4 = 0x404 then 12 else if a/4=0x405 then 7
    else if a/4 = 0x200f then e else if a/4 = 0x2002 then v
    else if a/4 = 0x2006 then lo else if a/4 = 0x200a then hi else 0xcafefeed
  word.toBitVec.extractLsb' (8*(a%4)) 8

private def regs (length : UInt32) : Registers := fun q =>
  if q=3 then 0xaaaa000000000001 else if q=4 then 0xbbbb000000000002
  else if q=5 then 0xcccc000000000003 else if q=19 then 0x1000 else if q=20 then 0x8000
  else if q=21 then 0xfeed000000000000 ||| length.toBitVec.zeroExtend 64 else if q=30 then 0x1234
  else 0x1122334455667788

private def original : State := ⟨regs 20,0x4000,0x9000,0xa⟩
private def observe (code : Array (BitVec 32)) (mem : Memory) (s : State) := do
  let r ← Oak.BDDUnique.ARM64Probe.keyHeader mem s
  let origin := s.pc + BitVec.ofNat 64 tailOffset
  let out ← returning code mem origin s.sp.toNat r
  return (out.regs 0#5,out.sp,origin+out.pc,out.regs 27#5)

example : tailOffset = 472 := by decide +kernel
-- The high input bit yields edge 5. All 64 bits of X0, stack release,
-- the absolute link target, and the restored final stack word are checked.
example : observe image (memory 0xbadc287a 1 3 2) original =
    some (5,0x9050,0x1234,0xcafefeedcafefeed) := by decide +kernel

-- The same normalized triple reached from an even high edge returns edge 4.
private def positive : State := { original with regs := fun q =>
  if q = 4 then 0xbbbb000000000003 else if q = 5 then 0xcccc000000000002 else original.regs q }
example : (homeReturning 0 (memory 0xbadc287a 1 3 2) positive).map (fun s => s.regs 0#5) =
    some 4 := by decide +kernel

-- A passing fingerprint cannot license a mismatch in any of the three words.
example : observe image (memory 0xbadc287a 0 3 2) original = none ∧
    observe image (memory 0xbadc287a 1 2 2) original = none ∧
    observe image (memory 0xbadc287a 1 3 3) original = none := by decide +kernel

-- A short span rejects even the bucket read. With a corrupt descriptor the
-- first two node loads remain in bounds, while only the high column crosses.
private def badHigh : Memory := fun a => if a = 0x100c then 18 else memory 0xbadc287a 1 3 2 a
example : observe image (memory 0xbadc287a 1 3 2) { original with regs := regs 15 } = none ∧
    observe image badHigh original = none := by decide +kernel

-- Redirecting the high-field descriptor load to the low column drops a real hit.
example : observe (image.set! 80 0xb9400a6c) (memory 0xbadc287a 1 3 2) original = none := by decide +kernel

-- Removing the complement changes the return value. Changing
-- RET from X30 to X19 reveals the value restored from the actual stack.
example : observe (image.set! 88 0x4a1f0199) (memory 0xbadc287a 1 3 2) original =
    some (4,0x9050,0x1234,0xcafefeedcafefeed) ∧
    observe (image.set! 103 0xd65f0260) (memory 0xbadc287a 1 3 2) original =
    some (5,0x9050,0xcafefeedcafefeed,0xcafefeedcafefeed) := by decide +kernel

-- Two rejected fingerprints at slots 3 and 4 precede the matching node at
-- slot 5. Stopping one round early cannot take the matching itinerary.
private def chain : Memory := fun a =>
  if a/4 = 0x200f || a/4 = 0x2010 then (0x12340002 : UInt32).toBitVec.extractLsb' (8*(a%4)) 8
  else if a/4 = 0x2011 then (0xbadc287a : UInt32).toBitVec.extractLsb' (8*(a%4)) 8
  else memory 0 1 3 2 a
example : (homeReturning 2 chain original).map (fun s => s.regs 0#5) = some 5 ∧
    (homeReturning 1 chain original).map (fun s => s.regs 0#5) = none := by decide +kernel

run_cmd do
  for name in [``NodeView.physical,``Match.of_state,``source_hit,``epilogue_returns,``live_hit,``home_hit] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
