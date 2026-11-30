import Oak.BDDUniqueARM64Probe
import Lean

open Oak.BDDUnique.ARM64Probe
open Oak.BDDUnique.ARM64Key (read)
open Oak.AArch64SpillMemory (Memory)
open Oak.AArch64BitwiseFunction (Registers)

-- Unique words [8,16), mask 7. Both descriptor fields and all bucket words
-- are supplied as bytes, independently of the Oak readCell model.
private def memory (first : Nat) (e next : UInt32) : Memory := fun a =>
  let base := 0x8000 + 4*(8+first)
  let after := 0x8000 + 4*(8+(first+1)%8)
  if a=0x1010 then 8 else if a=0x1014 then 7
  else if base ≤ a ∧ a < base+4 then e.toBitVec.extractLsb' (8*(a-base)) 8
  else if after ≤ a ∧ a < after+4 then next.toBitVec.extractLsb' (8*(a-after)) 8 else 0

private def registers (h hash len : UInt32) : Registers := fun q =>
  if q=3 then 0xaaaa000000000001 else if q=4 then 0xbbbb000000000002
  else if q=5 then 0xcccc000000000003 else if q=19 then 0x1000 else if q=20 then 0x8000
  else if q=21 then 0xfeed000000000000 ||| len.toBitVec.zeroExtend 64
  else if q=23 then h.toBitVec.zeroExtend 64 else if q=24 then hash.toBitVec.zeroExtend 64
  else if q=25 then 0xffffffffffffffff else 0xdeadbeefdeadbeef

private def pair (code : Array (BitVec 32)) (mem : Memory) (r : Registers) := do
  let next ← round code mem r
  let out ← header code mem next
  return (read out 23,read out 26,read out 27)

-- An occupied last bucket with a mismatching fingerprint wraps to slot zero.
example : pair image (memory 7 0x90000002 0x12345678) (registers 7 0x12340007 16) =
    some (0,0x12345678,2) := by decide +kernel

-- Empty and matching fingerprints take different control paths. At xor=mask
-- the emitted unsigned HI must fall through. Replacing it by HS wrongly walks.
example : pair image (memory 7 0 0x31) (registers 7 0x18 16) = none ∧
    pair image (memory 7 0x1f 0x31) (registers 7 0x18 16) = none ∧
    pair (image.set! 68 0x54000322) (memory 7 0x1f 0x31) (registers 7 0x18 16) =
      some (0,0x31,7) := by decide +kernel

-- A redirected backward B is rejected. A valid first probe on the shorter
-- span cannot justify the next load when its word index equals the length.
example : pair (image.set! 96 0x17ffffa1) (memory 7 0x90000002 0x31)
      (registers 7 0x12340007 16) = none ∧
    pair image (memory 6 0x90000002 0x31) (registers 6 0x12340006 15) = none := by decide +kernel

-- Start with dirty scratch registers at the taken unequal-edge arm. Its actual
-- normalization produces hash 0xbadc287b and home slot 3, then probes slot 4.
private def start : Oak.BDDUnique.ARM64Key.State := ⟨registers 99 0 16,0x4000,0x2000,0xa⟩
example : (do let s ← keyHeader (memory 3 2 0x11112222) start
              pair image (memory 3 2 0x11112222) s) =
    some (4,0x11112222,2) := by decide +kernel

run_cmd do
  for name in [``View.physical, ``shared_header, ``round_preserves, ``source_step,
      ``next_bucket, ``rejected_load_sites, ``home_collision] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
