import Oak.BDDUniqueARM64Miss
import Oak.AArch64NestedCall
import Oak.AArch64EdgeCopies

/-! Native BDD `mk` from its ABI symbol. PCs are byte offsets from the function
origin. The initial X0/X1 contain the layout/arena pointers; W2 is the arena
word count, W3 the variable, and W4/W5 the input edges. Stack and arena share
one byte memory. Instruction fetch, mapping and permissions use the same
immutable-code/no-fault assumptions as the other AArch64 projections. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Oak.BDDUnique.ARM64Entry
open Oak.AArch64BitwiseFunction (Registers readW readX writeW)
open Oak.AArch64SpillMemory (Memory storeBytes loadBytes writeReg)
open ARM64Key (Reg read)
abbrev State := Oak.AArch64NestedCall.State

/-- The suffix common to both arms is contained in the loop image. -/
def image : Array (BitVec 32) :=
  (ARM64Key.entryWords ++ ARM64Key.words ++ ARM64Key.probeWords.take 3 ++ ARM64Key.loopWords).toArray

inductive Op where
  | regular (d : Oak.AArch64NestedCall.Instruction)
  | wide (m : Oak.AArch64EdgeCopies.Move)
  | control (d : ARM64Probe.Op)
  deriving DecidableEq

def decodeAt (code : Array (BitVec 32)) (i : Nat) : Option Op := do
  let w ← code[i]?
  if let some d := Oak.AArch64NestedCall.decode w then return .regular d
  if let some m := Oak.AArch64EdgeCopies.decodeMove w then return .wide m
  match ← ARM64Probe.decodeAt code i with
  | d@(.branch ..) | d@(.jump ..) => return .control d
  | _ => none

private def fetch (code : Array (BitVec 32)) (pc : BitVec 64) : Option Op :=
  if pc.toNat % 4=0 then decodeAt code (pc.toNat/4) else none

-- Only fetched forms are listed. Each table entry is discharged against the
-- complete object by the kernel; execution below continues to fetch from it.
private def expected : Nat → Option Op
  | 0 => some (.regular (.spAdjust true 80))
  | 4 => some (.regular (.pair false 19 20 0))
  | 8 => some (.regular (.pair false 21 22 16))
  | 12 => some (.regular (.pair false 23 24 32))
  | 16 => some (.regular (.pair false 25 26 48))
  | 20 => some (.regular (.stack false true 27 64))
  | 24 => some (.wide ⟨19,0,false⟩)
  | 28 => some (.wide ⟨20,1,false⟩)
  | 32 => some (.regular (.mov 21 2))
  | 36 => some (.regular (.mov 9 31))
  | 40 => some (.control (.branch 4 (.word 5) .ne 15))
  | 48 => some (.regular (.mov 10 4))
  | 52 => some (.regular (.mov 9 10))
  | 56 => some (.control (.jump 135))
  | 540 => some (.regular (.mov 0 9))
  | 544 => some (.regular (.pair true 19 20 0))
  | 548 => some (.regular (.pair true 21 22 16))
  | 552 => some (.regular (.pair true 23 24 32))
  | 556 => some (.regular (.pair true 25 26 48))
  | 560 => some (.regular (.stack true true 27 64))
  | 564 => some (.regular (.spAdjust false 80))
  | 568 => some (.regular (.ret 30))
  | _ => none

private def covered : List (BitVec 64) := [0,4,8,12,16,20,24,28,32,36,40,48,52,56,540,544,548,552,556,560,564,568]
private theorem wordAt (pc : BitVec 64) (h : pc ∈ covered) : fetch image pc = expected pc.toNat := by
  have book : covered.all (fun pc => fetch image pc == expected pc.toNat) := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp book pc h)

def execute (origin : BitVec 64) (op : Op) (s : State) : Option State := match op with
  | .regular d => Oak.AArch64NestedCall.execute origin d s
  | .wide m => some {s with pc := s.pc+4, regs := Oak.AArch64EdgeCopies.applyMove 0 Oak.AArch64EdgeCopies.resize m s.regs}
  | .control d =>
    let (next,r) := ARM64Probe.step s.mem (s.pc.toNat/4) s.regs d
    some {s with pc := BitVec.ofNat 64 (4*next), regs := r}

/-- A compare immediately followed by its conditional branch is one transition. -/
def run (code : Array (BitVec 32)) (origin : BitVec 64) : Nat → State → Option State
  | 0,s => some s
  | k+1,s => do let op ← fetch code s.pc; let t ← execute origin op s; run code origin k t

private theorem linear {k : Nat} {s t : State} {out : Option State} {op : Op} {origin : BitVec 64}
    (fetched : fetch image s.pc = some op) (step : execute origin op s = some t)
    (rest : run image origin k t = out) : run image origin (k+1) s = out := by
  simpa only [run,fetched,Bind.bind,Option.bind,step] using rest

/-- Exact bytes written in the 80-byte frame: X19 through X27, at offsets
0 through 64. Padding at offsets 72 through 79 is not written. -/
def saved (m : Memory) (b : Nat) (r : Registers) : Memory :=
  let m := storeBytes 8 m b (r 19#5)
  let m := storeBytes 8 m (b+8) (r 20#5)
  let m := storeBytes 8 m (b+16) (r 21#5)
  let m := storeBytes 8 m (b+24) (r 22#5)
  let m := storeBytes 8 m (b+32) (r 23#5)
  let m := storeBytes 8 m (b+40) (r 24#5)
  let m := storeBytes 8 m (b+48) (r 25#5)
  let m := storeBytes 8 m (b+56) (r 26#5)
  storeBytes 8 m (b+64) (r 27#5)

theorem saved_outside (m : Memory) (b : Nat) (r : Registers) (a : Nat) (apart : a<b ∨ b+72≤a) :
    saved m b r a = m a := by
  simp (disch := omega) only [saved,Oak.AArch64SpillMemory.store_outside]

theorem saved_load (m : Memory) (b : Nat) (r : Registers) (addr len : Nat)
    (apart : addr+len≤b ∨ b+72≤addr) :
    loadBytes len (saved m b r) addr = loadBytes len m addr := by
  simp (disch := omega) only [saved,Oak.AArch64SpillMemory.load_disjoint]

open Oak.LRATHeaderMemory (Represents read32)

theorem saved_represents {m ptr a} (b : Nat) (r : Registers) (p : Represents m ptr a)
    (apart : ptr+a.size*4≤b ∨ b+80≤ptr) : Represents (saved m b r) ptr a := by
  intro i hi
  unfold read32
  rw [saved_load _ _ _ _ _ (by omega)]
  exact p i hi

theorem load_saved (m : Memory) (b : Nat) (r : Registers) {i : Nat} (valid : i<9) :
    loadBytes 8 (saved m b r) (b+8*i) = r (BitVec.ofNat 5 (19+i)) := by
  have atSlot (m : Memory) (a : Nat) (v : BitVec 64) : loadBytes 8 (storeBytes 8 m a v) a = v :=
    Oak.AArch64SpillMemory.load_store .x64 m a v
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases choices with h|h|h|h|h|h|h|h|h <;> subst i <;>
    simp (disch := omega) [saved,Oak.AArch64SpillMemory.load_disjoint,atSlot]

def homes (r : Registers) :=
  let r := writeReg r 19 (r 0#5)
  let r := writeReg r 20 (r 1#5)
  let r := writeW r 21 (readW r 2#5)
  writeW r 9 0

private theorem prologue (origin : BitVec 64) (m : Memory) (b : Nat) (r : Registers)
    (aligned : b%16=0) (room : b+80<2^64) :
    run image origin 10 ⟨r,b+80,m,0⟩ = some ⟨homes r,b,saved m b r,40⟩ := by
  have range : b+80<18446744073709551616 := room
  iterate 10
    apply linear
    case fetched => apply (wordAt _ (by dsimp only; decide +kernel)).trans; rfl
    case step =>
      conv => lhs; simp (disch := omega) [execute,Oak.AArch64NestedCall.execute,Oak.AArch64NestedCall.advance,
        Oak.AArch64NestedCall.validAccess,aligned,Nat.add_assoc,readX,readW,
        Oak.AArch64EdgeCopies.applyMove,Oak.AArch64EdgeCopies.resize]
      all_goals split <;> first | omega | rfl
  rfl

theorem run_add (code : Array (BitVec 32)) (origin : BitVec 64) (i j : Nat) (s : State) :
    run code origin (i+j) s = (run code origin i s).bind (run code origin j) := by
  induction i generalizing s with
  | zero => simp [run]
  | succ k ih =>
    simp only [Nat.succ_add,run,Option.bind_eq_bind,Option.bind_assoc]
    congr 1; funext d; congr 1; funext t; exact ih t

/-- Actual ABI entry through the first compare/branch. Equal low words take
byte PC 48 and unequal low words enter normalization at byte PC 60. -/
theorem entry_branch (origin : BitVec 64) (m : Memory) (b : Nat) (r : Registers)
    (aligned : b%16=0) (room : b+80<2^64) :
    run image origin 11 ⟨r,b+80,m,0⟩ = some ⟨homes r,b,saved m b r,
      if read r 4#5 = read r 5#5 then 48 else 60⟩ := by
  rw [show 11=10+1 from rfl,run_add,prologue _ _ _ _ aligned room]
  simp only [Option.bind_some]
  apply linear
  case fetched => apply (wordAt _ (by dsimp only; decide +kernel)).trans; rfl
  case step => rfl
  simp [run,ARM64Probe.operand,ARM64Probe.holds,ARM64Key.read,homes,
    readW,writeW,writeReg]
  split <;> rfl

private theorem linearPost {k : Nat} {s t : State} {op : Op} {origin : BitVec 64} {post : State → Prop}
    (fetched : fetch image s.pc = some op) (step : execute origin op s = some t)
    (rest : ∃ out, run image origin k t = some out ∧ post out) :
    ∃ out, run image origin (k+1) s = some out ∧ post out := by
  simpa only [run,fetched,Bind.bind,Option.bind,step] using rest

-- The actual return code reloads each saved doubleword before releasing SP.
private theorem equal_tail (origin : BitVec 64) (m : Memory) (b : Nat) (r : Registers)
    (aligned : b%16=0) (room : b+80<2^64) :
    ∃ out, run image origin 11 ⟨homes r,b,saved m b r,48⟩ = some out ∧
      out.regs 0#5 = (readW r 4#5).zeroExtend 64 ∧ out.sp = b+80 ∧ origin+out.pc = r 30#5 ∧
      out.mem = saved m b r ∧ ∀ q : Reg, 19≤q.toNat → q.toNat≤30 → out.regs q=r q := by
  have range : b+80<18446744073709551616 := room
  iterate 11
    apply linearPost
    case fetched => apply (wordAt _ (by dsimp only; decide +kernel)).trans; rfl
    case step =>
      conv => lhs; simp (disch := omega) [execute,Oak.AArch64NestedCall.execute,Oak.AArch64NestedCall.advance,
        Oak.AArch64NestedCall.validAccess,aligned,Nat.add_assoc,ARM64Probe.step,readX,readW]
      all_goals split <;> first | omega | rfl
  refine ⟨_,rfl,?_,rfl,?_,rfl,?_⟩
  · simp [readW,writeW,writeReg,homes,BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)]
  · simp [writeReg,writeW,homes]; rw [BitVec.add_comm,BitVec.sub_add_cancel]
  · intro q low high
    have choices : ∀ i : Reg, 19≤i.toNat → i.toNat≤30 →
        i=19#5 ∨ i=20#5 ∨ i=21#5 ∨ i=22#5 ∨ i=23#5 ∨ i=24#5 ∨ i=25#5 ∨
        i=26#5 ∨ i=27#5 ∨ i=28#5 ∨ i=29#5 ∨ i=30#5 := by decide +kernel
    rcases choices q low high with h|h|h|h|h|h|h|h|h|h|h|h <;> subst q <;> simp [writeReg,writeW,homes]
    all_goals first
    | exact load_saved m b r (i:=0) (by decide)
    | exact load_saved m b r (i:=1) (by decide)
    | exact load_saved m b r (i:=2) (by decide)
    | exact load_saved m b r (i:=3) (by decide)
    | exact load_saved m b r (i:=4) (by decide)
    | exact load_saved m b r (i:=5) (by decide)
    | exact load_saved m b r (i:=6) (by decide)
    | exact load_saved m b r (i:=7) (by decide)
    | exact load_saved m b r (i:=8) (by decide)

/-- Caller-visible result and all integer callee-saved registers, including the
incoming link. Memory outside the 72 save bytes (including frame padding) is
unchanged. The source branch ignores all arena words, for arbitrary fuel. -/
theorem equal_return (origin : BitVec 64) (m : Memory) (b : Nat) (r : Registers)
    (l : Oak.CNFEmission.Layout) (a : Array UInt32) (fuel : Nat)
    (aligned : b%16=0) (room : b+80<2^64) (equal : read r 4#5 = read r 5#5) :
    (∃ out, run image origin 22 ⟨r,b+80,m,0⟩ = some out ∧ out.regs 0#5 = (readW r 4#5).zeroExtend 64 ∧
      out.sp = b+80 ∧ origin+out.pc = r 30#5 ∧
      (∀ q : Reg, 19≤q.toNat → q.toNat≤30 → out.regs q=r q) ∧
      out.mem = saved m b r ∧ (∀ addr, addr<b ∨ b+72≤addr → out.mem addr=m addr) ∧
      (∀ ptr words, Represents m ptr words → ptr+words.size*4≤b ∨ b+80≤ptr →
        Represents out.mem ptr words)) ∧
    Oak.CNFEmission.mk l a (read r 3#5) (read r 4#5) (read r 5#5) fuel = some (read r 4#5,a) := by
  obtain ⟨out,runTail,w,sp,ret,frame,regs⟩ := equal_tail origin m b r aligned room
  refine ⟨⟨out,?_,w,sp,ret,regs,frame,(fun addr outside => frame ▸ saved_outside m b r addr outside),
    fun _ _ p apart => frame ▸ saved_represents b r p apart⟩,?_⟩
  · rw [show 22=11+11 from rfl,run_add,entry_branch _ _ _ _ aligned room,if_pos equal]
    exact runTail
  · simp [Oak.CNFEmission.mk,equal]

/-- Physical caller arguments in the native ABI locations, before register
homes or stack slots are initialized. Both read regions are disjoint from
the valid 80-byte frame. -/
structure Inputs (l : Oak.CNFEmission.Layout) (a : Array UInt32) (m : Memory)
    (b : Nat) (r : Registers) : Prop where
  mask : read32 m ((r 0#5).toNat+20) = l.umask.toBitVec
  start : read32 m ((r 0#5).toNat+16) = l.unique_at.toBitVec
  columns : ∀ c : ARM64Hit.Column, read32 m ((r 0#5).toNat+c.off) = (c.base l).toBitVec
  layoutFits : (r 0#5).toNat+24 ≤ 2^64
  represented : Represents m (r 1#5).toNat a
  spanFits : (r 1#5).toNat+a.size*4 ≤ 2^64
  length : (read r 2#5).toNat = a.size
  layoutApart : (r 0#5).toNat+24≤b ∨ b+80≤(r 0#5).toNat
  spanApart : (r 1#5).toNat+a.size*4≤b ∨ b+80≤(r 1#5).toNat

/-- The suffix uses absolute PC, word SP, and reads no incoming flags. -/
def keyState (origin : BitVec 64) (s : State) : ARM64Key.State :=
  ⟨s.regs,origin+s.pc,BitVec.ofNat 64 s.sp,0⟩

theorem physical_homes {l a m b r} (p : Inputs l a m b r) (origin : BitVec 64) :
    let s := keyState origin ⟨homes r,b,saved m b r,60⟩
    ARM64Key.Physical l a s (saved m b r) ∧ ARM64Hit.Descriptors l (saved m b r) s.regs := by
  have layout (off : Nat) (bound : off+4≤24) :
      read32 (saved m b r) ((r 0#5).toNat+off) = read32 m ((r 0#5).toNat+off) := by
    unfold read32
    rw [saved_load _ _ _ _ _ (by have := p.layoutApart; omega)]
  refine ⟨⟨?_,?_,p.layoutFits,saved_represents b r p.represented p.spanApart,p.spanFits,?_⟩,?_⟩
  · exact (layout 20 (by decide)).trans p.mask
  · exact (layout 16 (by decide)).trans p.start
  · simpa [keyState,homes,ARM64Key.read,readW,writeW,writeReg,
      BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)] using p.length
  · intro c
    exact (layout c.off (by cases c <;> decide)).trans (p.columns c)

/-- Chain the fetched official entry with the existing mixed occupied-probe
runner. Its returned PC is relative to the epilogue's address. -/
def returningHit (origin : BitVec 64) (k : Nat) (s : State) := do
  let next ← run image origin 11 s
  ARM64Miss.homeReturning k next.mem (keyState origin next)

theorem unequal_return {l a m b r k last} (origin : BitVec 64) (p : Inputs l a m b r)
    (g : Geometry l) (space : l.total.toNat ≤ a.size) (aligned : b%16=0) (room : b+80<2^64)
    (different : read r 4#5 ≠ read r 5#5)
    (path : let q := keyState origin ⟨r,b+80,m,0⟩
            ARM64Miss.Rejections l a (ARM64Key.key q) (read r 3#5) (ARM64Key.low q) (ARM64Key.high q)
              k (ARM64Key.key q &&& l.umask) last)
    (hit : let q := keyState origin ⟨r,b+80,m,0⟩
           ARM64Hit.Match l a last (ARM64Key.key q) (read r 3#5) (ARM64Key.low q) (ARM64Key.high q))
    (fuel : Nat) :
    let edge := ((entry l a last &&& l.umask) <<< (1:UInt32)) ^^^ (read r 5#5 &&& 1)
    (∃ out, returningHit origin k ⟨r,b+80,m,0⟩ = some out ∧
      out.regs 0#5 = edge.toBitVec.zeroExtend 64 ∧ out.sp = b+80 ∧
      (origin+60+BitVec.ofNat 64 ARM64Hit.tailOffset)+out.pc = r 30#5 ∧
      out.mem = saved m b r ∧ Represents out.mem (r 1#5).toNat a ∧
      ARM64Hit.Reloaded (saved m b r) b (homes r) out.regs) ∧
    Oak.CNFEmission.mk l a (read r 3#5) (read r 4#5) (read r 5#5) (fuel+2+k) = some (edge,a) := by
  let s := keyState origin ⟨homes r,b,saved m b r,60⟩
  have bsp : s.sp.toNat=b := by
    change b % (2^64) = b
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨phys,desc⟩ := physical_homes p origin
  obtain ⟨⟨out,finish,result,sp,ret,frame,reloaded⟩,source⟩ := ARM64Miss.home_hit s phys desc g space different path hit
    (bsp ▸ aligned) (bsp ▸ room) fuel
  refine ⟨⟨out,?_,result,bsp ▸ sp,ret,frame,frame ▸ saved_represents b r p.represented p.spanApart,
    bsp ▸ reloaded⟩,source⟩
  simp only [returningHit,entry_branch _ _ _ _ aligned room,if_neg different,Option.bind_eq_bind,Option.bind_some]
  exact finish

end Oak.BDDUnique.ARM64Entry
