import Oak.BDDUniqueARM64Insert
import Lean

open Oak.BDDUnique.ARM64Insert
open Oak.BDDUnique.ARM64Probe (image)
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)
open Oak.LRATHeaderMemory (read32)

private def layoutWords : Array UInt32 := #[3,0,3,6,9,7,17,7,49,3,97,97,16,3201,3217,0,3217]
private def dirty : UInt32 := 0x91929394
private def before (i : Nat) : UInt32 :=
  if i=0 then 0xffffffff else if i=1 then 1 else if i=2 || i=5 || i=8 then dirty
  else if i=7 then 2 else if i=11 then 1557565633 else if i=3201 then 2 else 0
private def after (i : Nat) : UInt32 :=
  if i=2 then 16 else if i=5 then 3 else if i=8 then 2 else if i=12 then 730955794
  else if i=3201 then 3 else before i
private def aliased (i : Nat) := if i<layoutWords.size then layoutWords.getD i 0 else before i

-- Form the actual three-node arena and normalized query using the checked
-- allocator, initializer and insertion. Compare every pre- and post-word to
-- the fixture used in the native execution, including the three dirty cells.
private def sourceFixture : Option Bool := do
  let l ← Oak.CNFEmission.layout_for 3 0 64
  let seed := (((Array.replicate l.total.toNat (0:UInt32)).setIfInBounds 2 dirty).setIfInBounds 5 dirty).setIfInBounds 8 dirty
  let (_,a) ← Oak.CNFEmission.solver_init l seed 128
  let (first,b) ← Oak.CNFEmission.mk l a 1 0 2 8
  let (off,c) ← Oak.CNFEmission.mk l b 16 3 2 8
  let (on,d) ← Oak.CNFEmission.mk l b 16 2 3 8
  let raw := #[l.cap,l.var_at,l.low_at,l.high_at,l.unique_at,l.umask,l.cache_at,l.cmask,l.stack_at,l.stack_cap,
    l.bits_at,l.selects_at,l.select_cap,l.state_at,l.clauses_at,l.clauses_cap,l.total]
  let (broken,e) ← Oak.CNFEmission.mk l (Array.ofFn (n:=3217) fun i => aliased i.val) 18 2 3 8
  pure (raw==layoutWords && [first,off,on,broken]==[2,4,5,5] && c==d &&
    b.size==3217 && c.size==3217 && (List.range b.size).all (fun i => b.getD i 0 == before i && c.getD i 0 == after i) &&
    e.getD 5 0 == 3 && e.getD 20 0 == 0)
#guard sourceFixture == some true

private def memory (alias : Bool) (badHigh : Bool) : Memory := fun a =>
  let base := if alias then 0x8000 else 0x1000
  let i := a/4-base/4
  let w : UInt32 := if base≤a && a<base+layoutWords.size*4 then
      if badHigh && i=3 then 3215 else layoutWords.getD i 0
    else if 0x8000≤a && a<0x8000+3217*4 then before (a/4-0x2000)
    else 0xa5a5a5a5
  w.toBitVec.extractLsb' (8*(a%4)) 8
private def regs (alias : Bool) (v flip : Nat) : Registers := fun q =>
  if q=0 then (if alias then 0x8000 else 0x1000) else if q=1 then 0x8000
  else if q=2 then 0xbeef000000000c91 else if q=3 then 0xaa00000000000000+v
  else if q=4 then 0xbb00000000000000+(if flip=1 then 2 else 3)
  else if q=5 then 0xcc00000000000002+flip else if q=30 then 0x1200 else 0xfeed000000000000+q.toNat

private def observed (code : Array (BitVec 32)) (k v flip : Nat)
    (alias := false) (badHigh := false) :=
  let r := regs alias v flip
  (returning 0x4000 k ⟨r,0x40050,memory alias badHigh,0⟩ code).map fun out =>
    let cell := fun (i : Nat) => (read32 out.mem (0x8000+i*4)).toNat
    let restored := ([19,20,21,22,23,24,25,26,27,28,29,30] : List (BitVec 5)).all fun q => out.regs q == r q
    ([(out.regs 0#5).toNat,out.sp,(0x4000+60+BitVec.ofNat 64 Oak.BDDUnique.ARM64Hit.tailOffset+out.pc).toNat,
      restored.toNat,(out.mem 0x40000).toNat,(out.mem 0x40048).toNat],
      [cell 2,cell 5,cell 8,cell 12,cell 3201,cell 3202,cell 11,cell 20])

private def expected (edge v lo hi packed count : Nat) :=
  some ([edge,0x40050,0x1200,1,19,0xa5],[v,lo,hi,packed,count,0,1557565633,0])

-- The initial occupied slot is two; the new bucket goes into three. On
-- either spelling, the normalized node fields and packed word are identical.
example : observed image 1 16 0 = expected 4 16 3 2 730955794 3 ∧
    observed image 1 16 1 = expected 5 16 3 2 730955794 3 ∧ (observed image 0 16 1).isNone := by decide +kernel

-- One decodable wrong source register per store. Every forged path still
-- returns edge 5 and properly restores the caller's registers and frame.
example : observed (image.set! 31 0xb82b5a87) 1 16 1 = expected 5 3 3 2 730955794 3 ∧
    observed (image.set! 36 0xb82b5a83) 1 16 1 = expected 5 16 16 2 730955794 3 ∧
    observed (image.set! 41 0xb82b5a83) 1 16 1 = expected 5 16 3 16 730955794 3 ∧
    observed (image.set! 51 0xb82b5a9b) 1 16 1 = expected 5 16 3 2 2 3 ∧
    observed (image.set! 57 0xb82c5a9b) 1 16 1 = expected 5 16 3 2 730955794 2 := by decide +kernel

-- AND in place of ORR zeroes the bucket. A bad high-column descriptor makes
-- the third target equal to the span length; B.HS blocks continuation through RET.
example : observed (image.set! 48 0x0a1b018c) 1 16 1 = expected 5 16 3 2 0 3 ∧
    (observed image 1 16 1 false true).isNone := by decide +kernel

-- Deliberately alias the descriptor and arena. The first store changes the
-- low_at descriptor from 3 to 18. The next store writes arena word 20,
-- while extracted Oak's by-value descriptor still targets index 5. The
-- unchanged return edge alone cannot detect this broken physical premise.
example : (observed image 0 18 1 true).map (fun (_,cells) => (cells[1]?,cells[7]?)) =
    some (some 7,some 3) := by decide +kernel

run_cmd do
  for name in [``visit_publishes,``abi_insert,``source_exit,``Oak.BDDUnique.ARM64Publication.represents,
      ``Oak.BDDUnique.ARM64Publication.byte_outside] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
