import Oak.BDDUniqueARM64Total
import Lean

open Oak.BDDUnique.ARM64Total
open Oak.BDDUnique.ARM64Probe (image)
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)
open Oak.LRATHeaderMemory (read32)
open Oak.CNFEmission (Layout)

private def memory (desc cells : Nat → UInt32) : Memory := fun a =>
  let w := if 0x8000≤a then cells (a/4-0x2000)
    else if 0x1000≤a then desc (a/4-0x400) else 0
  w.toBitVec.extractLsb' (8*(a%4)) 8

private def descriptor (cap varAt lowAt highAt unique mask stateAt : UInt32) : Nat → UInt32
  | 0 => cap | 1 => varAt | 2 => lowAt | 3 => highAt | 4 => unique | 5 => mask | 13 => stateAt | _ => 0
private def registers (len v lo hi : Nat) : Registers := fun q =>
  if q=0 then 0x1000 else if q=1 then 0x8000 else if q=2 then 0xbeef000000000000+len
  else if q=3 then 0xaaaa000000000000+v else if q=4 then 0xbbbb000000000000+lo
  else if q=5 then 0xcccc000000000000+hi else if q=30 then 0x1200 else 0xfeed000000000000+q.toNat

-- Capacity two, freshly initialized or containing node (1,0,2).
private def small (n i : Nat) : UInt32 :=
  if i=0 then 0xffffffff else if i=3162 then n.toUInt32 else if n=2 then
    if i=1 then 1 else if i=5 then 2 else if i=8 then 1557565633 else 0
  else 0

private def observed (code : Array (BitVec 32)) (n v lo hi : Nat) (len := 3178) (slots := 4) :=
  let m := memory (descriptor 2 0 2 4 6 3 3162) (small n)
  let r := registers len v lo hi
  (run 0x4000 slots ⟨r,0x40050,m,0⟩ code).map fun out =>
    let cell := fun (i : Nat) => (read32 out.mem (0x8000+i*4)).toNat
    let changed := (List.range 12).foldl (fun (mask : Nat) i =>
      let q := BitVec.ofNat 5 (19+i)
      if out.regs q=r q then mask else mask+2^i) 0
    [(out.regs 0#5).toNat,out.buckets,out.sp,out.target.toNat,cell 3162,cell 3163,changed]

private def expected (edge seen count flag : Nat) (changed := 0) := some [edge,seen,0x40050,0x1200,count,flag,changed]

-- One dispatcher receives no prescribed path. The equal case even takes
-- zero loop fuel and a zero-length span. Odd inputs re-use complemented edges.
example : observed image 1 1 7 7 0 0 = expected 7 0 1 0 ∧
    observed image 1 1 0 2 = expected 2 1 2 0 ∧
    observed image 2 1 1 3 = expected 3 1 2 0 ∧
    observed image 2 5 1 3 = expected 1 2 2 1 := by decide +kernel

-- Reversing the unsigned capacity comparison dynamically selects the wrong
-- exit below capacity. Jumping back to the same instruction consumes the
-- budget, while an invalid load at the span's first excluded word traps.
example : observed (image.set! 17 0x54000142) 1 1 0 2 = expected 0 1 1 1 ∧
    (observed (image.set! 93 0x14000000) 2 5 1 3).isNone ∧
    (observed image 2 5 1 3 3163).isNone := by decide +kernel

-- Load X27 from X26's saved slot. The node-hit edge, SP, return target,
-- bucket count and arena cells still agree. Only X27 (bit 8) is corrupted.
example : observed (image.set! 101 0xf9401ffb) 2 1 1 3 = expected 3 1 2 0 256 := by decide +kernel

-- Generate the deep collision fixture with actual allocator, initialization
-- and insertions. Two distinct exact hash collisions, a masked collision and
-- other tags force five rejections, including wraparound. Compare every
-- output arena word against the real extracted call at mask+2 fuel.
private def wrapped : Option Bool := do
  let l ← Oak.CNFEmission.layout_for 8 0 32
  let (_,empty) ← Oak.CNFEmission.solver_init l (Array.replicate l.total.toNat (0:UInt32)) 128
  let fuel := l.umask.toNat+2
  let mut a := empty
  for (v,lo,hi) in ([(2,0,2),(0x5f0465b7,5,2),(1,0x042b432d,4),(1,3,0x71bf6266),
      (10,1,2),(1,3,2)] : List (UInt32 × UInt32 × UInt32)) do
    let (_,next) ← Oak.CNFEmission.mk l a v lo hi fuel
    a := next
  let (edge,next) ← Oak.CNFEmission.mk l a 1 2 3 fuel
  let d := descriptor l.cap l.var_at l.low_at l.high_at l.unique_at l.umask l.state_at
  let m := memory d (fun i => a.getD i 0)
  let r := registers a.size 1 2 3
  let out ← run 0x4000 (l.umask.toNat+1) ⟨r,0x40050,m,0⟩
  return edge==13 && out.regs 0#5==edge.toBitVec.zeroExtend 64 && out.buckets==6 &&
    out.sp==0x40050 && out.target==r 30#5 &&
    (List.range 12).all (fun i => let q := BitVec.ofNat 5 (19+i); out.regs q==r q) &&
    (List.range next.size).all (fun i => read32 out.mem (0x8000+i*4)==(next.getD i 0).toBitVec)

#guard wrapped == some true

run_cmd do
  for name in [``total,``reference_result] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
