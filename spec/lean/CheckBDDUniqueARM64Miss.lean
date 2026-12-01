import Oak.BDDUniqueARM64Miss
import Lean

open Oak.BDDUnique.ARM64Miss
open Oak.BDDUnique.ARM64Probe (image)
open Oak.BDDUnique.ARM64Key (State read)
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)

-- Eight cells in each node column, sixteen buckets. Two distinct triples
-- hash to exactly the query's 32-bit hash; the third differs only in the
-- low four hash bits. All three are real fingerprint collisions.
private def prefixWords : Array UInt32 := #[
  0xffffffff,2,0x5f0465b7,1,1,10,1,0,
  0,0,5,0x042b432d,3,1,3,0,
  0,2,2,4,0x71bf6266,2,2,0,
  0xbadc2876,0,0,0,0,0,0,0,0,0,0,0x4b550071,0xbadc2872,0xbadc2873,0xbadc2874,0x7cc02c35]

private def arenaWord (i : Nat) : UInt32 := if i = 3336 then 7 else prefixWords.getD i 0

-- Build the table with the actual allocator, solver_init and six extracted
-- mk calls. Compare every arena word used by the native fixture, then
-- requery the complementary spelling and check the whole arena for writes.
private def produced : Option (List UInt32 × Bool × UInt32 × Bool) := do
  let l ← Oak.CNFEmission.layout_for 8 0 32
  let (_,empty) ← Oak.CNFEmission.solver_init l (Array.replicate l.total.toNat (0:UInt32)) 128
  let (e1,m) ← Oak.CNFEmission.mk l empty 2 0 2 32
  let (e2,m) ← Oak.CNFEmission.mk l m 0x5f0465b7 5 2 32
  let (e3,m) ← Oak.CNFEmission.mk l m 1 0x042b432d 4 32
  let (e4,m) ← Oak.CNFEmission.mk l m 1 3 0x71bf6266 32
  let (e5,m) ← Oak.CNFEmission.mk l m 10 1 2 32
  let (e6,m) ← Oak.CNFEmission.mk l m 1 3 2 32
  let (reused,out) ← Oak.CNFEmission.mk l m 1 2 3 32
  let represented := m.size == 3352 && (List.range m.size).all (fun i => m.getD i 0 == arenaWord i)
  pure ([e1,e2,e3,e4,e5,e6],represented,reused,out == m)

-- Run the allocator-sized source fixture using Lean's evaluator. The exact
-- collision hashes and the machine controls below are checked by the kernel.
#guard produced == some ([2,4,6,8,10,12],true,13,true)
example : Oak.BDDUnique.hashWord 0x5f0465b7 5 2 = 0xbadc287b ∧
    Oak.BDDUnique.hashWord 1 0x042b432d 4 = 0xbadc287b ∧
    Oak.BDDUnique.hashWord 1 3 0x71bf6266 = 0xbadc287c ∧
    Oak.BDDUnique.hashWord 1 3 2 = 0xbadc287b := by decide +kernel

private def memory : Memory := fun a =>
  let w : UInt32 := if a / 4 = 0x401 then 0 else if a/4 = 0x402 then 8
    else if a/4 = 0x403 then 16 else if a/4 = 0x404 then 24 else if a/4=0x405 then 15
    else if 0x8000 ≤ a && a < 0x8000+3352*4 then arenaWord (a/4-0x2000) else 0xcafefeed
  w.toBitVec.extractLsb' (8*(a%4)) 8
private def regs (h : UInt32) : Registers := fun q =>
  if q=3 then 0xaaaa000000000001 else if q=4 then 0xbbbb000000000002
  else if q=5 then 0xcccc000000000003 else if q=6 then 1 else if q=7 then 3 else if q=22 then 2
  else if q=19 then 0x1000 else if q=20 then 0x8000 else if q=21 then 0xfeed000000000d18
  else if q=23 then h.toBitVec.zeroExtend 64 else if q=24 then 0xbadc287b else if q=25 then 0xffffffff
  else if q=30 then 0x1234 else 0x1122334455667788
private def initial : State := ⟨regs 99,0x4000,0x40000,0xa⟩
private def next (code : Array (BitVec 32)) (mem : Memory) (h : UInt32) :=
  (round code mem (regs h)).map (fun r => read r 23#5)
private def result (k : Nat) := (homeReturning k memory initial).map fun out =>
  (out.regs 0#5,out.sp,initial.pc+BitVec.ofNat 64 Oak.BDDUnique.ARM64Hit.tailOffset+out.pc)

-- Tag, variable, low, high, tag, wrap, match. One fewer or one extra
-- rejection cannot reach the requested native return.
example : result 5 = some (13,0x40050,0x1234) ∧ result 4 = none ∧ result 6 = none := by decide +kernel

-- A variable mismatch jumps before either low or high can execute; a low
-- mismatch jumps before high. An invalid instruction in a skipped range is
-- harmless until a different input actually reaches it.
example : next (image.set! 73 0) memory 12 = some 13 ∧ next (image.set! 73 0) memory 13 = none ∧
    next (image.set! 80 0) memory 13 = some 14 ∧ next (image.set! 80 0) memory 14 = none := by decide +kernel

-- A corrupt high-column offset reaches the physical guard only if both
-- earlier fields match. Its word index equals the 3352-word span at node 4.
private def shortHigh : Memory := fun a => if a/4=0x403 then
  (3348 : UInt32).toBitVec.extractLsb' (8*(a%4)) 8 else memory a
example : next image shortHigh 12 = some 13 ∧ next image shortHigh 13 = some 14 ∧
    next image shortHigh 14 = none := by decide +kernel

-- Redirecting any of the three B.NE branches into the hit arm prevents the
-- required successor. Changing B.NE to B.HS incorrectly rejects a true hit.
-- Each mutated word still decodes as a supported conditional branch.
example : next (image.set! 72 0x540001e1) memory 12 = none ∧
    next (image.set! 79 0x54000101) memory 13 = none ∧
    next (image.set! 86 0x54000021) memory 14 = none ∧
    next (image.set! 86 0x54000082) memory 0 = some 1 ∧ next image memory 0 = none := by decide +kernel

run_cmd do
  for name in [``Miss.of_state,``round_preserves,``source_round,``home_hit] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
