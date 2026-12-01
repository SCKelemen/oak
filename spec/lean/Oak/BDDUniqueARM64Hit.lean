import Oak.BDDUniqueARM64Probe
import Oak.AArch64NestedCall

/-! A successful lookup in the live part of the `mk` table. Relative word PCs
come from the selected ELF symbol. We check the bucket, fingerprint, three
bounded node loads, the loop exit and the emitted stack restores and RET. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Hit
open Oak.AArch64BitwiseFunction (Registers readX)
open Oak.AArch64SpillMemory (Memory)
open Oak.CNFEmission (Layout NONE)
open ARM64Key (Reg read put raw_put read_put loadWord load_at Physical)
open ARM64Probe (Op decoded walk block step operand holds image load_put_other Frame Homes)

-- The loop may be entered at any valid candidate slot. The header projection
-- starts at PC 0 and checks reached PCs through the bucket load at PC 7.
def occupiedPCs := [8,61,62,63,64]
def occupiedOps : List (Nat × Op) :=
  [(8,.branch 26 (.literal 0) .ne 61),(61,.field 11 19 20),
   (62,.mask 27 26 11),(63,.xor 12 26 24),(64,.branch 12 (.word 11) .hi 90)]
theorem occupiedDecode : decoded image occupiedPCs = some occupiedOps := by decide +kernel
def selected (r : Registers) (mask e hash : UInt32) :=
  put (put (put r 11 mask) 27 (e &&& mask)) 12 (e ^^^ hash)
def occupied (code : Array (BitVec 32)) (mem : Memory) (r : Registers) :=
  block code mem occupiedPCs 8 66 r
private theorem select {r : Registers} {mem : Memory} {e mask hash : UInt32}
    (bucket : read r 26#5 = e) (live : e ≠ 0) (finger : (e ^^^ hash) ≤ mask)
    (tag : read r 24#5 = hash) (field : loadWord mem r 19#5 20 = mask) :
    occupied image mem r = some (selected r mask e hash) := by
  have noReject := UInt32.not_lt.mpr finger
  unfold occupied block walk
  rw [occupiedDecode]
  simp (disch := decide) [guard,occupiedOps,List.foldlM,step,operand,holds,selected,read_put,
    bucket,live,noReject,tag,field]

def fieldPCs (p : Nat) := [p,p+1,p+2,p+4,p+5]
def fieldOps (p off : Nat) (expected : Reg) : List (Nat × Op) :=
  [(p,.field 12 19 off),(p+1,.add 12 12 (.word 27)),(p+2,.branch 12 (.word 21) .hs 104),
   (p+4,.indexed 12 20 12),(p+5,.branch 12 (.word expected) .ne 90)]
theorem varDecode : decoded image (fieldPCs 66) = some (fieldOps 66 4 3) := by decide +kernel
theorem lowDecode : decoded image (fieldPCs 73) = some (fieldOps 73 8 7) := by decide +kernel
theorem highDecode : decoded image (fieldPCs 80) = some (fieldOps 80 12 22) := by decide +kernel
def checked (r : Registers) (base n value : UInt32) :=
  put (put (put r 12 base) 12 (base+n)) 12 value
def fieldAt (code : Array (BitVec 32)) (mem : Memory) (p : Nat) (r : Registers) :=
  block code mem (fieldPCs p) p (p+7) r
private theorem checkField {r : Registers} {mem : Memory} {p off : Nat} {w : Reg} {base n value : UInt32}
    (ops : decoded image (fieldPCs p) = some (fieldOps p off w))
    (other : w ≠ 12#5) (real : w ≠ 31#5) (want : read r w = value)
    (node : read r 27#5 = n) (field : loadWord mem r 19#5 off = base)
    (bound : base+n < read r 21#5) (cell : loadWord mem r 20#5 ((base+n).toNat*4) = value) :
    fieldAt image mem p r = some (checked r base n value) := by
  have safe := UInt32.not_le.mpr bound
  unfold fieldAt block walk
  rw [ops]
  simp (disch := decide) [guard,fieldOps,List.foldlM,step,operand,holds,read_put,load_put_other,
    field,node,safe,cell,other,real,want,checked,-UInt32.toNat_add]

def leavePCs := [87,88,89,93,0,1]
private def leaveOps : List (Nat × Op) :=
  [(87,.shiftOne 12 27),(88,.xor 25 12 6),(89,.jump 93),(93,.jump 0),
   (0,.allOnes 11),(1,.branch 25 (.word 11) .ne 94)]
private theorem leaveDecode : decoded image leavePCs = some leaveOps := by decide +kernel
private def finished (r : Registers) (n flip : UInt32) :=
  put (put (put r 12 (n <<< (1:UInt32))) 25 ((n <<< (1:UInt32)) ^^^ flip)) 11 NONE
def leave (code : Array (BitVec 32)) (mem : Memory) (r : Registers) :=
  block code mem leavePCs 87 94 r
private theorem leave_edge {r : Registers} {mem : Memory} {n flip : UInt32}
    (node : read r 27#5 = n) (sign : read r 6#5 = flip) (done : (n <<< (1:UInt32)) ^^^ flip ≠ NONE) :
    leave image mem r = some (finished r n flip) := by
  unfold leave block walk
  rw [leaveDecode]
  change (n <<< (1:UInt32)) ^^^ flip ≠ 0xffffffff at done
  simp (disch := decide) [guard,leaveOps,List.foldlM,step,operand,holds,finished,read_put,node,sign,NONE,done]

-- The machine enters the common return tail at word 94. Each of its ten
-- instructions is fetched at its current PC, including the final RET X30.
open Oak.AArch64NestedCall (Instruction)
private def epilogueOps : List Instruction :=
  [.mov 12 25,.mov 9 12,.mov 0 9,.pair true 19 20 0,.pair true 21 22 16,
   .pair true 23 24 32,.pair true 25 26 48,.stack true true 27 64,.spAdjust false 80,.ret 30]
private def decodeTail (code : Array (BitVec 32)) :=
  ((code.extract 94 104).toList).mapM Oak.AArch64NestedCall.decode
private theorem epilogueDecode : decodeTail image = some epilogueOps := by decide +kernel

def epilogue (code : Array (BitVec 32)) (origin : BitVec 64) (mem : Memory) (sp : Nat) (r : Registers) := do
  let ds ← decodeTail code
  Oak.AArch64NestedCall.run 10 origin ds ⟨r,sp,mem,0⟩

private theorem runStep {k : Nat} {origin : BitVec 64} {s t : Oak.AArch64NestedCall.State}
    {op : Instruction} {post : Oak.AArch64NestedCall.State → Prop}
    (fetch : Oak.AArch64NestedCall.fetch epilogueOps s.pc = some op)
    (stepped : Oak.AArch64NestedCall.execute origin op s = some t)
    (tail : ∃ out, Oak.AArch64NestedCall.run k origin epilogueOps t = some out ∧ post out) :
    ∃ out, Oak.AArch64NestedCall.run (k+1) origin epilogueOps s = some out ∧ post out := by
  simpa only [Oak.AArch64NestedCall.run,fetch,Bind.bind,Option.bind,stepped] using tail

/-- `origin` is the address of the common return tail. The relative PC after
RET denotes precisely the incoming link. Arbitrary saved values do not affect
X0 or the link, and the incoming frame is released. -/
theorem epilogue_restores (origin : BitVec 64) (mem : Memory) (sp : Nat) (r : Registers)
    (aligned : sp % 16 = 0) (room : sp+80 < 2^64) :
    ∃ out, epilogue image origin mem sp r = some out ∧
      out.regs 0 = (read r 25#5).toBitVec.zeroExtend 64 ∧ out.sp = sp+80 ∧
      origin+out.pc = r 30 ∧ out.mem = mem ∧
      (∀ i : Nat, i<9 → out.regs (BitVec.ofNat 5 (19+i)) =
        Oak.AArch64SpillMemory.loadBytes 8 mem (sp+8*i)) ∧
      out.regs 28#5 = r 28#5 ∧ out.regs 29#5 = r 29#5 ∧ out.regs 30#5 = r 30#5 := by
  unfold epilogue
  rw [epilogueDecode]
  simp only [Option.bind_eq_bind,Option.bind_some]
  have range : sp+80 < 18446744073709551616 := room
  iterate 10
    apply runStep
    case fetch => conv => lhs; simp [Oak.AArch64NestedCall.fetch,epilogueOps]
    case stepped =>
      conv => lhs; simp (disch := omega) [Oak.AArch64NestedCall.execute,Oak.AArch64NestedCall.advance,
        Oak.AArch64NestedCall.validAccess,aligned]
      all_goals split <;> first | omega | rfl
  refine ⟨_,rfl,?_,rfl,?_,rfl,?_,?_,?_,?_⟩
  · simp [ARM64Key.read,Oak.AArch64BitwiseFunction.readW,Oak.AArch64BitwiseFunction.writeW,
      Oak.AArch64SpillMemory.writeReg,BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)]
  · simp [Oak.AArch64BitwiseFunction.readX,Oak.AArch64SpillMemory.writeReg,
      Oak.AArch64BitwiseFunction.writeW]
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
  · intro i hi
    have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases choices with h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
  all_goals rfl

theorem epilogue_returns (origin : BitVec 64) (mem : Memory) (sp : Nat) (r : Registers)
    (aligned : sp % 16 = 0) (room : sp+80 < 2^64) :
    ∃ out, epilogue image origin mem sp r = some out ∧
      out.regs 0 = (read r 25#5).toBitVec.zeroExtend 64 ∧ out.sp = sp+80 ∧
      origin+out.pc = r 30 ∧ out.mem = mem := by
  obtain ⟨out,run,result,stack,ret,frame,_⟩ := epilogue_restores origin mem sp r aligned room
  exact ⟨out,run,result,stack,ret,frame⟩

inductive Column where | var | low | high deriving DecidableEq
namespace Column
def off : Column → Nat | .var => 4 | .low => 8 | .high => 12
def expected : Column → Reg | .var => 3 | .low => 7 | .high => 22
def cell (n : UInt32) : Column → Cell | .var => .var n | .low => .low n | .high => .high n
def base (l : Layout) : Column → UInt32 | .var => l.var_at | .low => l.low_at | .high => l.high_at
end Column

/-- The extra three descriptor fields first read on a passing fingerprint. -/
def Descriptors (l : Layout) (mem : Memory) (r : Registers) : Prop :=
  ∀ c : Column, Oak.LRATHeaderMemory.read32 mem ((r 19#5).toNat+c.off) = (c.base l).toBitVec

/-- Data-independent physical obligations for the three checked loads. -/
structure NodeView (l : Layout) (a : Array UInt32) (mem : Memory) (r : Registers) (n : UInt32) : Prop where
  descriptor : ∀ c : Column, loadWord mem r 19#5 c.off = c.base l
  bound : ∀ c : Column, c.base l+n < read r 21#5
  word : ∀ c : Column, loadWord mem r 20#5 ((c.base l+n).toNat*4) = readCell l a (c.cell n)

theorem NodeView.physical {l arena s mem n} (p : Physical l arena s mem) (desc : Descriptors l mem s.regs)
    (g : Geometry l) (space : l.total.toNat ≤ arena.size) (node : n<l.cap) : NodeView l arena mem s.regs n := by
  have valid (c : Column) : (c.base l+n).toNat < arena.size := by
    have ok : (c.cell n).valid l := by cases c <;> exact node
    have within := Nat.lt_of_lt_of_le (g.cells _ ok) space
    cases c <;> exact within
  refine ⟨?_,fun c => UInt32.lt_iff_toNat_lt.mpr (p.length ▸ valid c),?_⟩
  · intro c
    have off : c.off < 24 := by cases c <;> decide
    exact load_at _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left off _) p.layoutFits) (desc c)
  · intro c
    have scaled := Nat.mul_lt_mul_of_pos_right (valid c) (by decide : 0<4)
    have eq := load_at mem s.regs 20#5 ((c.base l+n).toNat*4) (arena.getD (c.base l+n).toNat 0)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left scaled _) p.spanFits) (p.represented _ (valid c))
    cases c <;> exact eq

theorem node_frame {l a mem r out n} (f : Frame r out) (v : NodeView l a mem r n) :
    NodeView l a mem out n := by
  have d := f 19#5 (by decide)
  have b := f 20#5 (by decide)
  have len := f.readAt 21#5 (by decide)
  exact ⟨by simpa only [loadWord,d] using v.descriptor,by simpa only [len] using v.bound,
    by simpa only [loadWord,b] using v.word⟩
private theorem checked_frame {r out : Registers} (f : Frame r out) (b n w : UInt32) :
    Frame r (checked out b n w) := ((f.put 12 _ (by decide)).put 12 _ (by decide)).put 12 _ (by decide)

/-- Nonempty bucket and exactly the three normalized fields of the requested node. -/
structure Match (l : Layout) (a : Array UInt32) (h hash v lo hi : UInt32) : Prop where
  occupied : entry l a h ≠ 0
  fingerprint : (entry l a h ^^^ hash) ≤ l.umask
  node : (entry l a h &&& l.umask) < l.cap
  var : readCell l a (.var (entry l a h &&& l.umask)) = v
  low : readCell l a (.low (entry l a h &&& l.umask)) = lo
  high : readCell l a (.high (entry l a h &&& l.umask)) = hi

def matchedPath (code : Array (BitVec 32)) (mem : Memory) (r : Registers) := do
  let r ← ARM64Probe.header code mem r
  let r ← occupied code mem r
  let r ← fieldAt code mem 66 r
  let r ← fieldAt code mem 73 r
  let r ← fieldAt code mem 80 r
  leave code mem r

private theorem reachReturn {l a mem r h hash} (live : ARM64Probe.Live l a mem r h hash)
    (hit : Match l a h hash (read r 3#5) (read r 7#5) (read r 22#5))
    (view : NodeView l a mem r (entry l a h &&& l.umask))
    (done : ((entry l a h &&& l.umask) <<< (1:UInt32)) ^^^ read r 6#5 ≠ NONE) :
    ∃ out, matchedPath image mem r = some out ∧
      read out 25#5 = ((entry l a h &&& l.umask) <<< (1:UInt32)) ^^^ read r 6#5 ∧
      out 28#5=r 28#5 ∧ out 29#5=r 29#5 ∧ out 30#5=r 30#5 := by
  let e := entry l a h
  let n := e &&& l.umask
  let rd := ARM64Probe.loaded r l.unique_at (l.unique_at+h) e
  let s := selected rd l.umask e hash
  let sv := checked s l.var_at n (read r 3#5)
  let sl := checked sv l.low_at n (read r 7#5)
  let sh := checked sl l.high_at n (read r 22#5)
  have f : Frame r rd := by
    have id : Frame r r := fun _ _ => rfl
    exact (((id.put 11 _ (by decide)).put 11 _ (by decide)).put 11 _ (by decide)).put 26 _ (by decide)
  have sf : Frame r s := ((f.put 11 _ (by decide)).put 27 _ (by decide)).put 12 _ (by decide)
  have vf : Frame r sv := checked_frame sf _ _ _
  have lf : Frame r sl := checked_frame vf _ _ _
  have hf : Frame r sh := checked_frame lf _ _ _
  have sel : occupied image mem rd = some s := by
    apply select (e:=e) (hash:=hash)
    · simp [rd,ARM64Probe.loaded,read_put]
    · exact hit.occupied
    · exact hit.fingerprint
    · simpa [rd,ARM64Probe.loaded,read_put] using live.key
    · simpa [rd,ARM64Probe.loaded,load_put_other] using live.view.mask
  have node : read s 27#5 = n := by simp [s,selected,read_put,n]
  have check {out : Registers} (fr : Frame r out) (nd : read out 27#5 = n) (p : Nat) (c : Column)
      (ops : decoded image (fieldPCs p) = some (fieldOps p c.off c.expected))
      (value : readCell l a (c.cell n) = read r c.expected) :
      fieldAt image mem p out = some (checked out (c.base l) n (read r c.expected)) := by
    have v := node_frame fr view
    apply checkField ops (by cases c <;> decide) (by cases c <;> decide)
      (fr.readAt c.expected (by cases c <;> decide)) nd (v.descriptor c) (v.bound c)
    exact (v.word c).trans value
  have varRun : fieldAt image mem 66 s = some sv := check sf node 66 .var varDecode hit.var
  have next {rs : Registers} (nd : read rs 27#5 = n) (b w : UInt32) :
      read (checked rs b n w) 27#5 = n := by simp [checked,read_put,nd]
  have lowNode := next node l.var_at (read r 3#5)
  have lowRun : fieldAt image mem 73 sv = some sl := check vf lowNode 73 .low lowDecode hit.low
  have highNode := next lowNode l.low_at (read r 7#5)
  have highRun : fieldAt image mem 80 sl = some sh := check lf highNode 80 .high highDecode hit.high
  have sign := hf.readAt 6#5 (by decide)
  have last := leave_edge (mem:=mem) (next highNode l.high_at (read r 22#5)) sign done
  refine ⟨finished sh n (read r 6#5),?_,by simp [finished,read_put,n,e],?_⟩
  · unfold matchedPath
    have first : ARM64Probe.header image mem r = some rd := ARM64Probe.load_header live
    simp only [first,sel,varRun,lowRun,highRun,Option.bind_eq_bind,Option.bind_some]
    exact last
  · exact ⟨by simpa [finished,raw_put] using hf 28#5 (by decide),
      by simpa [finished,raw_put] using hf 29#5 (by decide),
      by simpa [finished,raw_put] using hf 30#5 (by decide)⟩

/-- The mask, decoded index, and passing fingerprint follow from the interner's
representation invariant and agreement on the normalized triple. -/
theorem Match.of_state {l old a h v lo hi} (s : Oak.BDDUnique.State l old a)
    (idx : h≤l.umask) (occupied : entry l old h ≠ 0)
    (var : readCell l old (.var (entry l old h-1)) = v)
    (low : readCell l old (.low (entry l old h-1)) = lo)
    (high : readCell l old (.high (entry l old h-1)) = hi) :
    Match l a h (hashWord v lo hi) v lo hi := by
  obtain ⟨encoded,fit,vars,lows,highs⟩ := s.occupied idx occupied
  have encoded' : entry l a h = packed l.umask (hashWord v lo hi) (entry l old h-1) := by
    simpa only [nodeHash,var,low,high] using encoded
  obtain ⟨node,finger⟩ := split l.umask (hashWord v lo hi) (entry l old h-1) fit
  rw [← encoded'] at node finger
  have slot := s.slots h idx
  rw [if_neg occupied] at slot
  exact ⟨(mt (s.empty idx).mp occupied),finger,node ▸ slot.2.2.1,node ▸ vars.trans var,
    node ▸ lows.trans low,node ▸ highs.trans high⟩

theorem finished_ne {l n flip} (g : Geometry l) (valid : n<l.cap) (bit : flip ≤ (1 : UInt32)) :
    (n <<< (1:UInt32)) ^^^ flip ≠ NONE := by
  intro eq
  have small := g.cap
  have vn := UInt32.lt_iff_toNat_lt.mp valid
  have bn := UInt32.le_iff_toNat_le.mp bit
  have shifted : (n <<< (1:UInt32)).toNat < 2^31 := by
    rw [UInt32.toNat_shiftLeft]; change (n.toNat <<< 1) % 4294967296 < 2147483648
    rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]; omega
  have sig : flip.toNat < 2^31 := by change flip.toNat ≤ 1 at bn; omega
  have bound := Nat.xor_lt_two_pow shifted sig
  rw [← UInt32.toNat_xor,eq] at bound
  contradiction

theorem source_hit {l a h hash v lo hi flip} (g : Geometry l) (hit : Match l a h hash v lo hi)
    (bit : flip ≤ 1) (fuel : Nat) :
    let edge := ((entry l a h &&& l.umask) <<< (1:UInt32)) ^^^ flip
    Oak.CNFEmission.mk.loop1 l a v flip lo hi hash h NONE (fuel+2) = some (a,h,edge) := by
  let n := entry l a h &&& l.umask
  have e : a.getD (l.unique_at+h).toNat 0 = entry l a h := rfl
  have var : a.getD (l.var_at+n).toNat 0 = v := hit.var
  have low : a.getD (l.low_at+n).toNat 0 = lo := hit.low
  have high : a.getD (l.high_at+n).toNat 0 = hi := hit.high
  have done := finished_ne g hit.node bit
  rw [Oak.CNFEmission.mk.loop1]
  simp only [e,beq_self_eq_true,if_true,beq_eq_false_iff_ne.mpr hit.occupied,Bool.false_eq_true,
    if_false,hit.fingerprint,decide_true,← show n = entry l a h &&& l.umask from rfl,var,low,high,
    Bool.true_and,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  rw [Oak.CNFEmission.mk.loop1]
  simp only [n,beq_eq_false_iff_ne.mpr done,Bool.false_eq_true,if_false,Option.pure_def]

/-- `origin` is the architectural address of the first instruction of the
common epilogue. Its RET returns to the incoming link. The memory supplying
the represented arena and the saved register slots is shared and unchanged. -/
def returning (code : Array (BitVec 32)) (mem : Memory) (origin : BitVec 64) (sp : Nat) (r : Registers) := do
  let finished ← matchedPath code mem r
  epilogue code origin mem sp finished

/-- Values at the end of the matched-node path: X19–X27 are loaded
from the actual incoming frame, and X28–X30 survive the path in registers. -/
structure Reloaded (m : Memory) (sp : Nat) (before after : Registers) : Prop where
  slots : ∀ i : Nat, i<9 → after (BitVec.ofNat 5 (19+i)) =
    Oak.AArch64SpillMemory.loadBytes 8 m (sp+8*i)
  x28 : after 28#5=before 28#5
  x29 : after 29#5=before 29#5
  link : after 30#5=before 30#5

theorem live_hit {l a mem r h hash} (live : ARM64Probe.Live l a mem r h hash) (g : Geometry l)
    (hit : Match l a h hash (read r 3#5) (read r 7#5) (read r 22#5))
    (view : NodeView l a mem r (entry l a h &&& l.umask)) (bit : read r 6#5 ≤ 1)
    (origin : BitVec 64) (sp fuel : Nat) (aligned : sp%16=0) (room : sp+80<2^64) :
    let edge := ((entry l a h &&& l.umask) <<< (1:UInt32)) ^^^ read r 6#5
    (∃ out, returning image mem origin sp r = some out ∧ out.regs 0#5 = edge.toBitVec.zeroExtend 64 ∧
      out.sp = sp+80 ∧ origin+out.pc = r 30#5 ∧ out.mem = mem ∧ Reloaded mem sp r out.regs) ∧
    Oak.CNFEmission.mk.loop1 l a (read r 3#5) (read r 6#5) (read r 7#5) (read r 22#5)
      hash h NONE (fuel+2) = some (a,h,edge) := by
  obtain ⟨placed,run,edge,x28,x29,link⟩ := reachReturn live hit view (finished_ne g hit.node bit)
  obtain ⟨out,finish,result,stack,ret,frame,slots,rest28,rest29,rest30⟩ :=
    epilogue_restores origin mem sp placed aligned room
  refine ⟨⟨out,?_,edge ▸ result,stack,ret.trans link,frame,
    ⟨slots,rest28.trans x28,rest29.trans x29,rest30.trans link⟩⟩,source_hit g hit bit fuel⟩
  simp only [returning,run,Option.bind_eq_bind,Option.bind_some,finish]

/-- The selected code region begins at the taken unequal-cofactor destination.
The 21 normalization/hash words, 3 setup words, and 94 loop words precede the
common epilogue. Its PC is relative to that address in the stack/RET model. -/
def tailOffset : Nat := (ARM64Key.words.length + 3 + 94) * 4

/-- A finite sequence of occupied buckets rejected by the unsigned fingerprint
comparison. The final bucket may be the home slot or reached after wrap. -/
inductive Rejections (l : Layout) (a : Array UInt32) (hash : UInt32) : Nat → UInt32 → UInt32 → Prop where
  | stop (h) : Rejections l a hash 0 h h
  | next {h last k} (occupied : entry l a h ≠ 0) (reject : l.umask < (entry l a h ^^^ hash))
      (rest : Rejections l a hash k (ARM64Probe.successor l h) last) : Rejections l a hash (k+1) h last

def rounds (code : Array (BitVec 32)) (mem : Memory) : Nat → Registers → Option Registers
  | 0,r => some r
  | k+1,r => do let next ← ARM64Probe.round code mem r; rounds code mem k next

private theorem rejection_run {l a hash k h last mem r} (path : Rejections l a hash k h last)
    (live : ARM64Probe.Live l a mem r h hash) :
    ∃ out, rounds image mem k r = some out ∧ ARM64Probe.Live l a mem out last hash ∧ Frame r out := by
  induction path generalizing r with
  | stop => exact ⟨r,rfl,live,fun _ _ => rfl⟩
  | next occupied mismatch _ ih =>
    obtain ⟨next,run,ready,_,fr⟩ := ARM64Probe.round_framed live occupied mismatch
    obtain ⟨out,finish,reached,fr'⟩ := ih ready
    exact ⟨out,by simp only [rounds,run,Option.bind_eq_bind,Option.bind_some,finish],reached,
      fun q keep => (fr' q keep).trans (fr q keep)⟩

private theorem rejection_source {l a hash k h last} (path : Rejections l a hash k h last)
    (v flip lo hi : UInt32) (fuel : Nat) :
    Oak.CNFEmission.mk.loop1 l a v flip lo hi hash h NONE (fuel+k) =
      Oak.CNFEmission.mk.loop1 l a v flip lo hi hash last NONE fuel := by
  induction path with
  | stop => rfl
  | next occupied mismatch _ ih =>
    rw [Nat.add_succ,ARM64Probe.source_step _ _ _ _ _ _ _ _ _ occupied mismatch,ih]

theorem next_homes {s r next} (h : Homes s r) (f : Frame r next) : Homes s next :=
  ⟨(f.readAt _ (by decide)).trans h.var,(f.readAt _ (by decide)).trans h.sign,
   (f.readAt _ (by decide)).trans h.low,(f.readAt _ (by decide)).trans h.high,
   (f _ (by decide)).trans h.descriptor,(f _ (by decide)).trans h.arena,
   (f.readAt _ (by decide)).trans h.length,(f _ (by decide)).trans h.link,
   (f _ (by decide)).trans h.x28,(f _ (by decide)).trans h.x29⟩

def homeReturning (rejected : Nat) (mem : Memory) (s : ARM64Key.State) := do
  let r ← ARM64Probe.keyHeader mem s
  let next ← rounds image mem rejected r
  returning image mem (s.pc + BitVec.ofNat 64 tailOffset) s.sp.toNat next

theorem source_finish {l : Layout} {a out : Array UInt32} {v x y e last : UInt32} {fuel : Nat}
    (different : x ≠ y)
    (run : let f := y &&& 1
           let lo := x ^^^ f
           let hi := y ^^^ f
           let key := hashWord v lo hi
           Oak.CNFEmission.mk.loop1 l a v f lo hi key (key &&& l.umask) NONE fuel = some (out,last,e)) :
    Oak.CNFEmission.mk l a v x y fuel = some (e,out) := by
  have hash : Oak.CNFEmission.hash3 v (x ^^^ (y &&& 1)) (y ^^^ (y &&& 1)) fuel =
      some (hashWord v (x ^^^ (y &&& 1)) (y ^^^ (y &&& 1))) := rfl
  simp only [Oak.CNFEmission.mk,beq_eq_false_iff_ne.mpr different,Bool.false_eq_true,if_false,hash,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,run]

/-- Join any reached loop header carrying the original inputs to a successful
native return and the corresponding source loop exit. -/
theorem finish_homes {l a mem r last} (s : ARM64Key.State) (homes : Homes s r)
    (live : ARM64Probe.Live l a mem r last (ARM64Key.key s)) (p : Physical l a s mem)
    (desc : Descriptors l mem s.regs) (g : Geometry l) (space : l.total.toNat ≤ a.size)
    (hit : Match l a last (ARM64Key.key s) (read s.regs 3#5) (ARM64Key.low s) (ARM64Key.high s))
    (aligned : s.sp.toNat % 16 = 0) (room : s.sp.toNat+80 < 2^64) (fuel : Nat) :
    let edge := ((entry l a last &&& l.umask) <<< (1:UInt32)) ^^^ ARM64Key.flip s
    (∃ out, returning image mem (s.pc + BitVec.ofNat 64 tailOffset) s.sp.toNat r = some out ∧
      out.regs 0#5 = edge.toBitVec.zeroExtend 64 ∧ out.sp = s.sp.toNat+80 ∧
      (s.pc + BitVec.ofNat 64 tailOffset)+out.pc = s.regs 30#5 ∧ out.mem=mem ∧
      Reloaded mem s.sp.toNat s.regs out.regs) ∧
    Oak.CNFEmission.mk.loop1 l a (read s.regs 3#5) (ARM64Key.flip s) (ARM64Key.low s) (ARM64Key.high s)
      (ARM64Key.key s) last NONE (fuel+2) = some (a,last,edge) := by
  have here := NodeView.physical p desc g space hit.node
  have atR : NodeView l a mem r (entry l a last &&& l.umask) :=
    ⟨by simpa only [loadWord,homes.descriptor] using here.descriptor,
     by simpa only [homes.length] using here.bound,by simpa only [loadWord,homes.arena] using here.word⟩
  have hitR : Match l a last (ARM64Key.key s) (read r 3#5) (read r 7#5) (read r 22#5) := by
    rw [homes.var,homes.low,homes.high]; exact hit
  have bit : ARM64Key.flip s ≤ 1 := UInt32.and_le_right
  obtain ⟨⟨out,run,result,stack,ret,frame,reloaded⟩,loop⟩ := live_hit live g hitR atR (homes.sign ▸ bit)
    (s.pc+BitVec.ofNat 64 tailOffset) s.sp.toNat fuel aligned room
  rw [homes.var,homes.sign,homes.low,homes.high] at loop
  exact ⟨⟨out,run,homes.sign ▸ result,stack,ret.trans homes.link,frame,
    ⟨reloaded.slots,reloaded.x28.trans homes.x28,reloaded.x29.trans homes.x29,reloaded.link.trans homes.link⟩⟩,loop⟩

/-- Matching after any finite run of rejected fingerprints returns the exact complemented edge.
All W inputs may have dirty X upper halves. Geometry supplies the three span
bounds, and excludes the reserved pending result. The represented byte arena
and the extracted Oak arena are unchanged. The theorem begins after the
entry prologue, with mapped little-endian memory and a valid saved stack. -/
theorem home_hit {l a mem k last} (s : ARM64Key.State) (p : Physical l a s mem)
    (desc : Descriptors l mem s.regs) (g : Geometry l) (space : l.total.toNat ≤ a.size)
    (different : read s.regs 4#5 ≠ read s.regs 5#5)
    (misses : Rejections l a (ARM64Key.key s) k (ARM64Key.key s &&& l.umask) last)
    (hit : Match l a last (ARM64Key.key s) (read s.regs 3#5)
      (ARM64Key.low s) (ARM64Key.high s))
    (aligned : s.sp.toNat % 16 = 0) (room : s.sp.toNat+80 < 2^64) (fuel : Nat) :
    let edge := ((entry l a last &&& l.umask) <<< (1:UInt32)) ^^^ ARM64Key.flip s
    (∃ out, homeReturning k mem s = some out ∧ out.regs 0#5 = edge.toBitVec.zeroExtend 64 ∧
      out.sp = s.sp.toNat+80 ∧ (s.pc + BitVec.ofNat 64 tailOffset)+out.pc = s.regs 30#5 ∧ out.mem=mem ∧
      Reloaded mem s.sp.toNat s.regs out.regs) ∧
    Oak.CNFEmission.mk l a (read s.regs 3#5) (read s.regs 4#5) (read s.regs 5#5) (fuel+2+k) = some (edge,a) := by
  obtain ⟨start,setup,initial,home⟩ := ARM64Probe.home_homes s (ARM64Probe.View.physical p g space)
  obtain ⟨r,skips,live,fr⟩ := rejection_run misses home
  have homes := next_homes initial fr
  obtain ⟨native,loop⟩ := finish_homes s homes live p desc g space hit aligned room fuel
  refine ⟨?_,source_finish different ((rejection_source misses _ _ _ _ (fuel+2)).trans loop)⟩
  simpa only [homeReturning,setup,skips,Option.bind_eq_bind,Option.bind_some] using native

end Oak.BDDUnique.ARM64Hit
