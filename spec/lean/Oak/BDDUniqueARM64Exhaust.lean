import Oak.BDDUniqueARM64Entry

/-! The selected native BDD interner at an empty slot whose unsigned node
count reaches capacity. Word PCs in this module are relative to the probe loop.
The source returns the complemented false edge and sets one cell. The native
store and the caller's saved register slots share one byte-addressed memory. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Oak.BDDUnique.ARM64Exhaust
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory storeBytes loadBytes)
open Oak.CNFEmission (Layout NONE)
open Oak.LRATHeaderMemory (Represents read32)
open ARM64Key (Reg read put raw_put read_put loadWord load_at)
open ARM64Probe (image Op decoded block walk step operand holds load_put_other)

private def testPCs := [8,10,11,12,14,15,16,18,19]
private def testOps : List (Nat × Op) :=
  [(8,.branch 26 (.literal 0) .ne 61),(10,.field 11 19 52),(11,.add 11 11 (.literal 0)),
   (12,.branch 11 (.word 21) .hs 104),(14,.indexed 27 20 11),(15,.field 11 19 0),
   (16,.branch 27 (.word 11) .lo 27),(18,.field 11 19 52),(19,.add 11 11 (.literal 1))]
private theorem testsDecoded : decoded image testPCs = some testOps := by decide +kernel

/-- This physical view includes both span guards and both layout words read
by the capacity check. The implementation rereads state_at before the store. -/
structure View (l : Layout) (a : Array UInt32) (m : Memory) (r : Registers) : Prop where
  state : loadWord m r 19#5 52 = l.state_at
  capacity : loadWord m r 19#5 0 = l.cap
  countBound : l.state_at < read r 21#5
  flagBound : l.state_at+1 < read r 21#5
  countWord : loadWord m r 20#5 (l.state_at.toNat*4) = count l a

private def prepared (r : Registers) (l : Layout) (n : UInt32) :=
  let r := put (put r 11 l.state_at) 11 l.state_at
  let r := put (put r 27 n) 11 l.cap
  put (put r 11 l.state_at) 11 (l.state_at+1)

private theorem test_run {l a m r} (v : View l a m r) (empty : read r 26#5=0)
    (full : l.cap ≤ count l a) :
    block image m testPCs 8 20 r = some (prepared r l (count l a)) := by
  have within := UInt32.not_le.mpr v.countBound
  have noRoom := UInt32.not_lt.mpr full
  unfold block walk
  rw [testsDecoded]
  simp (disch := decide) [guard,testOps,List.foldlM,step,operand,holds,read_put,load_put_other,
    v.state,v.capacity,v.countWord,empty,within,noRoom,prepared,-UInt32.toNat_add]

-- Extend the read-only probe interpreter with the actual W move forms and
-- scaled W-index store used here. Every listed PC and branch is validated.
inductive Action where
  | probe (op : Op)
  | literal (dst : Reg) (value : UInt32)
  | move (dst src : Reg)
  | store (src base index : Reg)
  | union (dst lhs rhs : Reg)
  deriving DecidableEq

def decode (code : Array (BitVec 32)) (pc : Nat) : Option Action := do
  let w ← code[pc]?
  if let some op := ARM64Probe.decodeAt code pc then return .probe op
  if let some (.movZ d v) := ARM64Key.decode w then return .literal d v
  if let some (.mov d s) := Oak.AArch64NestedCall.decode w then return .move d s
  let base := w.extractLsb' 5 5
  if w &&& 0xffe0fc00 = 0x2a000000 then
    return .union (w.extractLsb' 0 5) base (w.extractLsb' 16 5)
  if w &&& 0xffe0fc00 = 0xb8205800 ∧ base≠31 then
    return .store (w.extractLsb' 0 5) base (w.extractLsb' 16 5)
  none

def writeWord (m : Memory) (base : BitVec 64) (i value : UInt32) :=
  storeBytes 4 m ((base.toNat+i.toNat*4)%2^64) (value.toBitVec.zeroExtend 64)

def applyAction (pc : Nat) (r : Registers) (m : Memory) : Action → Nat × Registers × Memory
  | .probe op => let (next,r) := step m pc r op; (next,r,m)
  | .literal d v => (pc+1,put r d v,m)
  | .move d s => (pc+1,put r d (read r s),m)
  | .store s base i => (pc+1,r,writeWord m (r base) (read r i) (read r s))
  | .union d a b => (pc+1,put r d (read r a ||| read r b),m)

private def finishPCs := [20,21,23,24,25,26,60,93,0,1]
private def finishOps : List (Nat × Action) :=
  [(20,.literal 10 1),(21,.probe (.branch 11 (.word 21) .hs 104)),(23,.store 10 20 11),
   (24,.move 10 31),(25,.probe (.xor 25 6 10)),(26,.probe (.jump 60)),(60,.probe (.jump 93)),
   (93,.probe (.jump 0)),(0,.probe (.allOnes 11)),(1,.probe (.branch 25 (.word 11) .ne 94))]
def actions (code : Array (BitVec 32)) (pcs : List Nat) :=
  pcs.mapM fun pc => (decode code pc).map (fun op => (pc,op))

def actionBlock (code : Array (BitVec 32)) (pcs : List Nat) (start stop : Nat) (m : Memory) (r : Registers) := do
  let ops ← actions code pcs
  let (pc,r,m) ← ops.foldlM (fun (pc,r,m) (place,op) => do
    guard (pc=place); pure (applyAction pc r m op)) (start,r,m)
  guard (pc=stop)
  pure (r,m)

private theorem storesDecoded : actions image finishPCs = some finishOps := by decide +kernel

def finish (code : Array (BitVec 32)) (m : Memory) (r : Registers) := actionBlock code finishPCs 20 94 m r

private def marked (r : Registers) (flip : UInt32) := put (put (put (put r 10 1) 10 0) 25 flip) 11 NONE

private theorem finish_run {m r i flip} (index : read r 11#5=i) (within : i < read r 21#5)
    (sign : read r 6#5=flip) (done : flip≠NONE) :
    finish image m r = some (marked r flip,writeWord m (r 20#5) i 1) := by
  have safe := UInt32.not_le.mpr within
  change flip ≠ 0xffffffff at done
  unfold finish actionBlock
  rw [storesDecoded]
  simp (disch := decide) [guard,finishOps,List.foldlM,applyAction,step,operand,holds,
    read_put,index,sign,safe,done,marked,NONE]
  rfl

def visit (code : Array (BitVec 32)) (m : Memory) (r : Registers) := do
  let rd ← ARM64Probe.header code m r
  let ready ← block code m testPCs 8 20 rd
  finish code m ready

private theorem tested {l a m r h hash} (live : ARM64Probe.Live l a m r h hash) (v : View l a m r)
    (empty : entry l a h=0) (full : l.cap≤count l a) (bit : read r 6#5≤1) :
    ∃ endRegs, visit image m r = some (endRegs,writeWord m (r 20#5) (l.state_at+1) 1) ∧
      read endRegs 25#5=read r 6#5 ∧ endRegs 28#5=r 28#5 ∧ endRegs 29#5=r 29#5 ∧ endRegs 30#5=r 30#5 := by
  let rd := ARM64Probe.loaded r l.unique_at (l.unique_at+h) 0
  let pre := prepared rd l (count l a)
  have readSlot : ARM64Probe.header image m r = some rd := by
    simpa only [rd,empty] using ARM64Probe.load_header live
  have vrd : View l a m rd := ⟨v.state,v.capacity,v.countBound,v.flagBound,v.countWord⟩
  have atTest := test_run vrd (by simp [rd,ARM64Probe.loaded,read_put]) full
  have bound : read r 6#5≠NONE := by
    intro eq
    rw [eq] at bit
    contradiction
  have finish' := finish_run (r:=pre) (m:=m) (i:=l.state_at+1) (flip:=read r 6#5)
    (by simp [pre,prepared,read_put]) (by exact v.flagBound) (by rfl) bound
  refine ⟨marked pre (read r 6#5),?_,?_,rfl,rfl,rfl⟩
  · simp only [visit,readSlot,Option.bind_eq_bind,Option.bind_some,atTest]
    exact finish'
  · simp [marked,read_put]

def flagIndex (l : Layout) := (l.state_at+1).toNat
def updated (l : Layout) (a : Array UInt32) := store l a .exceeded 1
def flagAddress (l : Layout) (ptr : Nat) := ptr+flagIndex l*4
def published (l : Layout) (m : Memory) (ptr : Nat) := storeBytes 4 m (flagAddress l ptr) 1

/-- Bytes outside the spill slots and the single flag word have their
original values, including the eight bytes of padding in the stack frame. -/
theorem caller_byte (l : Layout) (m : Memory) (b : Nat) (r : Registers) (addr : Nat)
    (stack : addr<b ∨ b+72≤addr)
    (flag : addr<flagAddress l (r 1#5).toNat ∨ flagAddress l (r 1#5).toNat+4≤addr) :
    published l (ARM64Entry.saved m b r) (r 1#5).toNat addr=m addr :=
  (Oak.AArch64SpillMemory.store_outside _ _ _ _ _ flag).trans (ARM64Entry.saved_outside m b r addr stack)

theorem source_exit {l a v f lo hi key h} (empty : entry l a h = 0)
    (full : l.cap ≤ count l a) (done : f≠NONE) (fuel : Nat) :
    Oak.CNFEmission.mk.loop1 l a v f lo hi key h NONE (fuel+2) = some (updated l a,h,f) := by
  have e : a.getD (l.unique_at+h).toNat 0 = 0 := empty
  have cap : l.cap ≤ a.getD (l.state_at+Oak.CNFEmission.STATE_COUNT).toNat 0 := full
  rw [Oak.CNFEmission.mk.loop1]
  simp only [beq_self_eq_true,if_true,e,cap,decide_true,Oak.CNFEmission.BDD_FALSE,UInt32.zero_xor,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  rw [Oak.CNFEmission.mk.loop1]
  simp only [beq_eq_false_iff_ne.mpr done,Bool.false_eq_true,if_false,Option.pure_def]
  rfl

theorem represents_published {l a m ptr} (g : Geometry l) (space : l.total.toNat≤a.size)
    (p : Represents m ptr a) : Represents (published l m ptr) ptr (updated l a) := by
  have valid : flagIndex l < a.size := Nat.lt_of_lt_of_le (g.cells .exceeded trivial) space
  intro i hi
  change i < (a.setIfInBounds (flagIndex l) 1).size at hi
  simp only [Array.size_setIfInBounds] at hi
  change read32 (published l m ptr) (ptr+i*4) = ((a.setIfInBounds (flagIndex l) 1).getD i 0).toBitVec
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  by_cases same : flagIndex l=i
  · subst i
    simp [valid]
    have one (addr : Nat) : read32 (storeBytes 4 m addr 1) addr = 1#32 := by
      simp [read32,loadBytes,storeBytes,Nat.add_assoc]
    exact one (flagAddress l ptr)
  · simp [same]
    unfold read32 published flagAddress
    rw [Oak.AArch64SpillMemory.load_disjoint _ _ _ _ _ _ (by omega)]
    simpa only [Array.getD_eq_getD_getElem?,read32] using p i hi

/-- Additional descriptor reads specific to the empty arm. state_at is the
Layout word at byte offset 52, beyond the five words used on occupied hits. -/
structure Fields (l : Layout) (m : Memory) (b : Nat) (r : Registers) : Prop where
  capacity : read32 m (r 0#5).toNat = l.cap.toBitVec
  state : read32 m ((r 0#5).toNat+52) = l.state_at.toBitVec
  fits : (r 0#5).toNat+56 ≤ 2^64
  apart : (r 0#5).toNat+56≤b ∨ b+80≤(r 0#5).toNat

theorem view_after {l a m b r} (p : ARM64Entry.Inputs l a m b r)
    (fields : Fields l m b r) (g : Geometry l) (space : l.total.toNat≤a.size)
    {regs : Registers} (ptr : regs 20#5=r 1#5) (d : regs 19#5=r 0#5) (len : read regs 21#5=read r 2#5) :
    View l a (ARM64Entry.saved m b r) regs := by
  let mem := ARM64Entry.saved m b r
  have withinC : l.state_at.toNat < a.size := by
    simpa [Cell.addr,Oak.CNFEmission.STATE_COUNT] using (Nat.lt_of_lt_of_le (g.cells .count trivial) space)
  have withinF : (l.state_at+1).toNat < a.size := Nat.lt_of_lt_of_le (g.cells .exceeded trivial) space
  have keep (off : Nat) (small : off+4≤56) :
      read32 mem ((r 0#5).toNat+off) = read32 m ((r 0#5).toNat+off) := by
    unfold read32 mem
    rw [ARM64Entry.saved_load _ _ _ _ _ (by have := fields.apart; omega)]
  have field (off : Nat) (small : off+4≤56) (w : UInt32)
      (raw : read32 m ((r 0#5).toNat+off) = w.toBitVec) : loadWord mem regs 19#5 off=w := by
    apply load_at
    · rw [d]; have := fields.fits; omega
    · rw [d,keep off small]; exact raw
  have words := ARM64Entry.saved_represents b r p.represented p.spanApart
  refine ⟨field 52 (by decide) _ fields.state,field 0 (by decide) _ fields.capacity,
    UInt32.lt_iff_toNat_lt.mpr (len ▸ p.length ▸ withinC),
    UInt32.lt_iff_toNat_lt.mpr (len ▸ p.length ▸ withinF),?_⟩
  apply load_at
  · rw [ptr]; have := p.spanFits; omega
  · rw [ptr]
    simpa [count,readCell,Cell.addr,Oak.CNFEmission.STATE_COUNT] using words _ withinC

/-- ABI entry, normalization, a bounded sequence of arbitrary occupied misses,
the empty bucket visit with its actual memory update, and the common RET. -/
def returningVia (worker : Array (BitVec 32) → Memory → Registers → Option (Registers × Memory))
    (origin : BitVec 64) (k : Nat) (input : ARM64Entry.State)
    (loopCode := image) := do
  let entry ← ARM64Entry.run ARM64Entry.image origin 11 input
  let s := ARM64Entry.keyState origin entry
  let start ← ARM64Probe.keyHeader entry.mem s
  let r ← ARM64Miss.rounds loopCode entry.mem k start
  let (endRegs,m) ← worker loopCode entry.mem r
  ARM64Hit.epilogue loopCode (s.pc + BitVec.ofNat 64 ARM64Hit.tailOffset) m s.sp.toNat endRegs

def returning (origin : BitVec 64) (k : Nat) (input : ARM64Entry.State) (loopCode := image) :=
  returningVia visit origin k input loopCode

/-- The selected hash/normalization code and an arbitrary mixed miss prefix
establish the same live inputs for every empty-bucket continuation. -/
theorem reach {l a m k last} (s : ARM64Key.State) (phys : ARM64Key.Physical l a s m)
    (desc : ARM64Hit.Descriptors l m s.regs) (g : Geometry l) (space : l.total.toNat≤a.size)
    (path : ARM64Miss.Rejections l a (ARM64Key.key s) (read s.regs 3#5) (ARM64Key.low s) (ARM64Key.high s)
      k (ARM64Key.key s &&& l.umask) last) :
    ∃ start atSlot, ARM64Probe.keyHeader m s=some start ∧ ARM64Miss.rounds image m k start=some atSlot ∧
      ARM64Probe.Homes s atSlot ∧ ARM64Probe.Live l a m atSlot last (ARM64Key.key s) := by
  obtain ⟨start,setup,homes,live⟩ := ARM64Probe.home_homes s (ARM64Probe.View.physical phys g space)
  have nodes (n : UInt32) (ok : n<l.cap) : ARM64Hit.NodeView l a m start n := by
    have here := ARM64Hit.NodeView.physical phys desc g space ok
    exact ⟨by simpa only [loadWord,homes.descriptor] using here.descriptor,
      by simpa only [homes.length] using here.bound,by simpa only [loadWord,homes.arena] using here.word⟩
  obtain ⟨atSlot,run,reached,fr⟩ := ARM64Miss.mixed_run path live homes.var homes.low homes.high nodes
  exact ⟨start,atSlot,setup,run,ARM64Hit.next_homes homes fr,reached⟩

theorem restored_registers {out r : Registers} (fromSlots : ∀ i : Nat, i<9 →
    out (BitVec.ofNat 5 (19+i)) = r (BitVec.ofNat 5 (19+i))) (x28 : out 28#5=r 28#5)
    (x29 : out 29#5=r 29#5) (link : out 30#5=r 30#5) (q : Reg) (low : 19≤q.toNat) (high : q.toNat≤30) :
    out q=r q := by
  by_cases inSlots : q.toNat<28
  · let i := q.toNat-19
    have valid : i<9 := by dsimp [i]; omega
    have id : BitVec.ofNat 5 (19+i)=q := by
      simp only [show 19+i=q.toNat by dsimp [i]; omega,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact id ▸ fromSlots i valid
  · have choice : ∀ q : Reg, 28≤q.toNat → q.toNat≤30 → q=28#5 ∨ q=29#5 ∨ q=30#5 := by decide +kernel
    rcases choice q (by omega) high with eq|eq|eq <;> subst q <;> assumption

/-- An empty slot reached with no remaining nodes sets exactly the four bytes
of STATE_EXCEEDED, in addition to the ABI saves. All stack slots
needed for restoration are disjoint from this word. Origin-relative return
PC is expressed relative to the common epilogue, as in the other native
interner proofs. -/
theorem abi_exhaust {l a m b r k last} (origin : BitVec 64) (p : ARM64Entry.Inputs l a m b r)
    (fields : Fields l m b r) (g : Geometry l) (space : l.total.toNat ≤ a.size)
    (aligned : b%16=0) (room : b+80<2^64) (different : read r 4#5 ≠ read r 5#5)
    (path : let q := ARM64Entry.keyState origin ⟨r,b+80,m,0⟩
            ARM64Miss.Rejections l a (ARM64Key.key q) (read r 3#5) (ARM64Key.low q) (ARM64Key.high q)
              k (ARM64Key.key q &&& l.umask) last)
    (empty : entry l a last=0) (full : l.cap ≤ count l a) (fuel : Nat) :
    let edge := read r 5#5 &&& 1
    let ptr := (r 1#5).toNat
    (∃ out, returning origin k ⟨r,b+80,m,0⟩ = some out ∧
      out.regs 0#5=edge.toBitVec.zeroExtend 64 ∧ out.sp=b+80 ∧
      (origin+60+BitVec.ofNat 64 ARM64Hit.tailOffset)+out.pc=r 30#5 ∧
      (∀ q : Reg, 19≤q.toNat → q.toNat≤30 → out.regs q=r q) ∧
      out.mem=published l (ARM64Entry.saved m b r) ptr ∧ Represents out.mem ptr (updated l a) ∧
      (∀ addr, addr<b ∨ b+72≤addr → addr<flagAddress l ptr ∨ flagAddress l ptr+4≤addr → out.mem addr=m addr)) ∧
    Oak.CNFEmission.mk l a (read r 3#5) (read r 4#5) (read r 5#5) (fuel+2+k) = some (edge,updated l a) := by
  let mem := ARM64Entry.saved m b r
  let s := ARM64Entry.keyState origin ⟨ARM64Entry.homes r,b,mem,60⟩
  have bsp : s.sp.toNat=b := by change b%(2^64)=b; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨phys,desc⟩ := ARM64Entry.physical_homes p origin
  obtain ⟨start,atSlot,setup,run,h,reached⟩ := reach s phys desc g space path
  have pointer : atSlot 20#5=r 1#5 := h.arena
  have descriptor : atSlot 19#5=r 0#5 := h.descriptor
  have length : read atSlot 21#5=read r 2#5 := h.length.trans (by
    simp [s,ARM64Entry.keyState,ARM64Entry.homes,ARM64Key.read,Oak.AArch64BitwiseFunction.readW,
      Oak.AArch64BitwiseFunction.writeW,Oak.AArch64SpillMemory.writeReg,
      BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)])
  have sign : read atSlot 6#5=read r 5#5 &&& 1 := h.sign
  have bit : (read r 5#5 &&& 1) ≤ 1 := UInt32.and_le_right
  have done : (read r 5#5 &&& 1)≠NONE := by intro eq; rw [eq] at bit; contradiction
  have within : flagIndex l<a.size := Nat.lt_of_lt_of_le (g.cells .exceeded trivial) space
  have raw : writeWord mem (atSlot 20#5) (l.state_at+1) 1 = published l mem (r 1#5).toNat := by
    rw [pointer]
    unfold writeWord published flagAddress
    change storeBytes 4 mem (((r 1#5).toNat+flagIndex l*4)%2^64) 1 = _
    rw [Nat.mod_eq_of_lt (by have := p.spanFits; omega)]
  obtain ⟨placed,visitRun,edge,x28,x29,x30⟩ :=
    tested reached (view_after p fields g space pointer descriptor length) empty full (sign ▸ bit)
  rw [raw] at visitRun
  let finalMem := published l mem (r 1#5).toNat
  obtain ⟨out,tail,value,sp,ret,frame,reloaded,rest28,rest29,rest30⟩ :=
    ARM64Hit.epilogue_restores (s.pc+BitVec.ofNat 64 ARM64Hit.tailOffset) finalMem b placed aligned room
  have slots (i : Nat) (valid : i<9) : out.regs (BitVec.ofNat 5 (19+i))=r (BitVec.ofNat 5 (19+i)) := by
    rw [reloaded i valid]
    unfold finalMem published flagAddress
    rw [Oak.AArch64SpillMemory.load_disjoint _ _ _ _ _ _ (by have := p.spanApart; omega)]
    exact ARM64Entry.load_saved m b r valid
  have regs := restored_registers slots (rest28.trans (x28.trans h.x28)) (rest29.trans (x29.trans h.x29))
    (rest30.trans (x30.trans h.link))
  refine ⟨⟨out,?_,value.trans (congrArg (fun x : UInt32 => x.toBitVec.zeroExtend 64) (edge.trans sign)),sp,ret.trans (x30.trans h.link),regs,frame,?_,
    fun addr stack flag => frame ▸ caller_byte l m b r addr stack flag⟩,?_⟩
  · simp only [returning,returningVia,ARM64Entry.entry_branch _ _ _ _ aligned room,if_neg different,
      Option.bind_eq_bind,Option.bind_some]
    change (do let first ← ARM64Probe.keyHeader mem s
               let cur ← ARM64Miss.rounds image mem k first
               let (endRegs,m) ← visit image mem cur
               ARM64Hit.epilogue image (s.pc+BitVec.ofNat 64 ARM64Hit.tailOffset) m s.sp.toNat endRegs) = _
    change ARM64Probe.keyHeader mem s = some start at setup
    change ARM64Miss.rounds image mem k start = some atSlot at run
    change visit image mem atSlot = some (placed,finalMem) at visitRun
    simp only [setup,Option.bind_eq_bind,Option.bind_some,run,visitRun,bsp]
    exact tail
  · exact frame ▸ represents_published g space (ARM64Entry.saved_represents b r p.represented p.spanApart)
  · apply ARM64Hit.source_finish different
    exact (ARM64Miss.mixed_source path _ (fuel+2)).trans (source_exit empty full done fuel)

end Oak.BDDUnique.ARM64Exhaust
