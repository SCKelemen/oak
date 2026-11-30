import Oak.BDDUniqueARM64Key
import Lean

open Oak.BDDUnique.ARM64Key
open Oak.AArch64SpillMemory (Memory)

private def inputs (length : UInt32) : State where
  regs := fun q =>
    if q=3 then 0xaaaaaaaa00000001 else if q=4 then 0xbbbbbbbb00000002
    else if q=5 then 0xcccccccc00000003 else if q=19 then 0x1000
    else if q=20 then 0x8000 else if q=21 then 0xf0f0f0f000000000 ||| length.toBitVec.zeroExtend 64
    else 0xfeedface00000000
  pc := 0x4000
  sp := 0x2000
  nzcv := 0xa

-- unique_at = 16, umask = 7. The nonzero bytes encode different words at
-- adjacent buckets, so an incorrect mask, scaling, or low-bit flip is visible.
private def memory : Memory := fun a =>
  if a=0x1010 then 16 else if a=0x1014 then 7
  else if a=0x8048 then 0xad else if a=0x804c then 0x78 else if a=0x804d then 0x56
  else if a=0x804e then 0x34 else if a=0x804f then 0x12 else 0

example : (execute bytes (inputs 20)).map (fun s =>
    (read s.regs 6, read s.regs 7, read s.regs 22, s.regs 24, s.pc, s.nzcv)) =
    some (1,3,2,0xbadc287b,0x4054,0xa) := by decide +kernel

example : keyProbe memory (inputs 20)=some 0x12345678 ∧ keyProbe memory (inputs 19)=none := by
  decide +kernel

-- A legal change to the low half of the first hash multiplier changes the
-- computed key. An X-register multiply is outside the proved W decoder.
example : (execute ((words.set 3 0x528f364a).flatMap Oak.RiscVBranchEncoding.wordBytes)
      (inputs 20)).map (fun s => read s.regs 24) ≠ some 0xbadc287b ∧
    decode 0x9b0a7c77 = none := by decide +kernel

-- Reject truncated output even when the malformed byte follows a complete probe.
example : probe (probeBytes ++ [0]) memory (inputs 20).regs = none := by decide +kernel

run_cmd do
  for name in [``normalized_key, ``source_continuation, ``frame, ``probe_result, ``first_bucket] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
