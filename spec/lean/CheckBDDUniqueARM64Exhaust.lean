import Oak.BDDUniqueARM64Exhaust
import Lean

open Oak.BDDUnique.ARM64Exhaust
open Oak.BDDUnique.ARM64Probe (image)
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)
open Oak.LRATHeaderMemory (read32)

-- Capacity two reserves node zero. Inserting (1,0,2) fills the arena.
-- The other query (5,0,2) collides at slot two, then finds slot three empty.
private def word (n i : Nat) : UInt32 :=
  if i=0 then 0xffffffff else if i=3162 then n.toUInt32 else if n=2 then
    if i=1 then 1 else if i=5 then 2 else if i=8 then 1557565633 else 0
  else 0

private def sourceFixture : Option Bool := do
  let l ← Oak.CNFEmission.layout_for 2 0 64
  let (_,a) ← Oak.CNFEmission.solver_init l (Array.replicate l.total.toNat (0:UInt32)) 128
  let (node,b) ← Oak.CNFEmission.mk l a 1 0 2 8
  let (fresh,_) ← Oak.CNFEmission.mk l a 0 0 2 8
  let (off,c) ← Oak.CNFEmission.mk l b 5 0 2 8
  let (on,d) ← Oak.CNFEmission.mk l b 5 1 3 8
  let (direct,e) ← Oak.CNFEmission.mk l b 0 0 2 8
  let actual := fun (m : Array UInt32) n => m.size == l.total.toNat && (List.range m.size).all (fun i => m.getD i 0 == word n i)
  pure ([l.cap,l.var_at,l.low_at,l.high_at,l.unique_at,l.umask,l.state_at,l.total] == [2,0,2,4,6,3,3162,3178] &&
    actual a 1 && actual b 2 && [node,fresh,off,on,direct]==[2,2,0,1,0] &&
    c==b.setIfInBounds 3163 1 && d==c && e==c)
#guard sourceFixture == some true

private def memory (n : Nat) : Memory := fun a =>
  let w : UInt32 := if a/4=0x400 then 2 else if a/4=0x401 then 0 else if a/4=0x402 then 2
    else if a/4=0x403 then 4 else if a/4=0x404 then 6 else if a/4=0x405 then 3
    else if a/4=0x40d then 3162 else if 0x8000≤a && a<0x8000+3178*4 then word n (a/4-0x2000)
    else 0xa5a5a5a5
  w.toBitVec.extractLsb' (8*(a%4)) 8
private def regs (v flip len : Nat) : Registers := fun q =>
  if q=0 then 0x1000 else if q=1 then 0x8000 else if q=2 then 0xbeef000000000000+len
  else if q=3 then 0xaaaa000000000000+v else if q=4 then 0xbbbb000000000000+flip
  else if q=5 then 0xcccc000000000002+flip else if q=30 then 0x1200 else 0xfeed000000000000+q.toNat

private def observed (code : Array (BitVec 32)) (k v flip : Nat) (n := 2) (len := 3178) :=
  let r := regs v flip len
  (returning 0x4000 k ⟨r,0x40050,memory n,0⟩ code).map fun out =>
    let cell := fun (i : Nat) => (read32 out.mem (0x8000+i*4)).toNat
    let restored := ([19,20,21,22,23,24,25,26,27,28,29,30] : List (BitVec 5)).all fun q => out.regs q == r q
    [(out.regs 0#5).toNat,out.sp,(0x4000+60+BitVec.ofNat 64 Oak.BDDUnique.ARM64Hit.tailOffset+out.pc).toNat,
      restored.toNat,cell 3162,cell 3163,cell 2,(out.mem 0x40000).toNat,(out.mem 0x40048).toNat]

private def expected (edge count flag other : Nat) := some [edge,0x40050,0x1200,1,count,flag,other,19,0xa5]

-- Actual ABI entry through prior occupied miss, exhaustion, stack reloads
-- and RET, on both complemented spellings and on a direct empty home.
example : observed image 1 5 0 = expected 0 2 1 0 ∧ observed image 1 5 1 = expected 1 2 1 0 ∧
    observed image 0 0 0 = expected 0 2 1 0 ∧ (observed image 0 5 0).isNone := by decide +kernel

-- Count = cap must exhaust. Reversing the unsigned B.LO at word 17
-- rejects that observation and falsely reports exhaustion below capacity.
example : (observed (image.set! 17 0x54000142) 1 5 0).isNone ∧
    (observed image 0 0 0 1).isNone ∧ observed (image.set! 17 0x54000142) 0 0 0 1 = expected 0 1 1 0 := by
  decide +kernel

-- The producer reaches equality, while the actual unsigned guard also takes
-- the full branch for a high-bit mismatched count in an arbitrary arena.
example : observed image 0 0 0 0x80000000 = expected 0 0x80000000 1 0 := by decide +kernel

-- The store's value and index are independent: MOVZ #2 changes the
-- flag value; STR with W27 as index overwrites arena word two instead.
example : observed (image.set! 20 0x5280004a) 1 5 0 = expected 0 2 2 0 ∧
    observed (image.set! 23 0xb83b5a8a) 1 5 0 = expected 0 2 0 1 := by decide +kernel

-- The count cell fits a 3163-word span; the exceeded cell is its first
-- out-of-range word. A B.HI forgery at the store guard permits the write.
example : (observed image 1 5 0 2 3163).isNone ∧
    observed (image.set! 22 0x54000a48) 1 5 0 2 3163 = expected 0 2 1 0 := by decide +kernel

run_cmd do
  for name in [``caller_byte,``source_exit,``represents_published,``abi_exhaust] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
