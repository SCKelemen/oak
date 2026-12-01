import Oak.BDDUniqueARM64Publication

/-! A fresh node in the selected native BDD interner. Each block checks
its actual word PCs, including the unsigned bounds branch before each store.
The layout descriptor is reread from the progressively updated memory. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Oak.BDDUnique.ARM64Insert
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory loadBytes)
open Oak.LRATHeaderMemory (Represents read32)
open Oak.CNFEmission (Layout NONE)
open ARM64Key (Reg read put raw_put read_put loadWord)
open ARM64Probe (image Op decoded block walk step operand holds load_put_other)
open ARM64Exhaust (Action actions actionBlock applyAction writeWord)
open ARM64Publication (bytes storeAt insertion)

private def testPCs := [8,10,11,12,14,15,16]
private def testOps : List (Nat × Op) :=
  [(8,.branch 26 (.literal 0) .ne 61),(10,.field 11 19 52),(11,.add 11 11 (.literal 0)),
   (12,.branch 11 (.word 21) .hs 104),(14,.indexed 27 20 11),(15,.field 11 19 0),
   (16,.branch 27 (.word 11) .lo 27)]
private theorem testsDecoded : decoded image testPCs = some testOps := by decide +kernel

private def prepared (r : Registers) (l : Layout) (n : UInt32) :=
  put (put (put (put r 11 l.state_at) 11 l.state_at) 27 n) 11 l.cap

private theorem test_run {l a m r} (v : ARM64Exhaust.View l a m r) (empty : read r 26#5=0)
    (room : count l a < l.cap) : block image m testPCs 8 27 r = some (prepared r l (count l a)) := by
  have within := UInt32.not_le.mpr v.countBound
  unfold block walk
  rw [testsDecoded]
  simp (disch := decide) [guard,testOps,List.foldlM,step,operand,holds,read_put,load_put_other,
    v.state,v.capacity,v.countWord,empty,within,room,prepared]

private def colPCs (p : Nat) := [p,p+1,p+2,p+4]
private def colOps (p off : Nat) (src : Reg) : List (Nat × Action) :=
  [(p,.probe (.field 11 19 off)),(p+1,.probe (.add 11 11 (.word 27))),
   (p+2,.probe (.branch 11 (.word 21) .hs 104)),(p+4,.store src 20 11)]
private theorem varDecode : actions image (colPCs 27) = some (colOps 27 4 3) := by decide +kernel
private theorem lowDecode : actions image (colPCs 32) = some (colOps 32 8 7) := by decide +kernel
private theorem highDecode : actions image (colPCs 37) = some (colOps 37 12 22) := by decide +kernel

private def columnReg (r : Registers) (base n : UInt32) := put (put r 11 base) 11 (base+n)
private theorem column {p off src m r base n v}
    (ops : actions image (colPCs p) = some (colOps p off src)) (distinct : src≠11#5) (real : src≠31#5)
    (field : loadWord m r 19#5 off=base) (node : read r 27#5=n) (value : read r src=v)
    (bound : base+n<read r 21#5) :
    actionBlock image (colPCs p) p (p+5) m r = some (columnReg r base n,writeWord m (r 20#5) (base+n) v) := by
  have safe := UInt32.not_le.mpr bound
  unfold actionBlock
  rw [ops]
  simp (disch := omega) [guard,colOps,List.foldlM,applyAction,step,operand,holds,read_put,
    field,node,value,distinct,real,safe,columnReg,Nat.add_assoc]
  rfl

private def bucketPCs := [42,43,44,45,46,47,48,49,51]
private def bucketOps : List (Nat × Action) :=
  [(42,.probe (.field 11 19 16)),(43,.probe (.add 11 11 (.word 23))),
   (44,.probe (.field 10 19 20)),(45,.probe (.allOnes 12)),(46,.probe (.xor 10 10 12)),
   (47,.probe (.mask 12 24 10)),(48,.union 12 12 27),
   (49,.probe (.branch 11 (.word 21) .hs 104)),(51,.store 12 20 11)]
private theorem bucketDecode : actions image bucketPCs = some bucketOps := by decide +kernel
private def bucketReg (r : Registers) (base h mask hash n : UInt32) :=
  let r := put (put r 11 base) 11 (base+h)
  let r := put (put (put r 10 mask) 12 NONE) 10 (mask ^^^ NONE)
  put (put r 12 (hash &&& (mask ^^^ NONE))) 12 (packed mask hash n)

private theorem bucket {m r base h mask hash n}
    (baseWord : loadWord m r 19#5 16=base) (maskWord : loadWord m r 19#5 20=mask)
    (slot : read r 23#5=h) (query : read r 24#5=hash) (node : read r 27#5=n)
    (bound : base+h<read r 21#5) :
    actionBlock image bucketPCs 42 52 m r = some (bucketReg r base h mask hash n,
      writeWord m (r 20#5) (base+h) (packed mask hash n)) := by
  have safe := UInt32.not_le.mpr bound
  unfold actionBlock
  rw [bucketDecode]
  simp (disch := decide) [guard,bucketOps,List.foldlM,applyAction,step,operand,holds,read_put,
    load_put_other,baseWord,maskWord,slot,query,node,safe,bucketReg,packed,NONE]
  rfl

private def countPCs := [52,53,54,55,57,58,59,60,93,0,1]
private def countOps : List (Nat × Action) :=
  [(52,.probe (.field 12 19 52)),(53,.probe (.add 12 12 (.literal 0))),
   (54,.probe (.add 11 27 (.literal 1))),(55,.probe (.branch 12 (.word 21) .hs 104)),
   (57,.store 11 20 12),(58,.probe (.shiftOne 11 27)),(59,.probe (.xor 25 11 6)),
   (60,.probe (.jump 93)),(93,.probe (.jump 0)),(0,.probe (.allOnes 11)),
   (1,.probe (.branch 25 (.word 11) .ne 94))]
private theorem countDecode : actions image countPCs = some countOps := by decide +kernel
private def countReg (r : Registers) (base n flip : UInt32) :=
  let r := put (put r 12 base) 12 base
  let r := put (put r 11 (n+1)) 11 (n <<< (1:UInt32))
  put (put r 25 ((n <<< (1:UInt32)) ^^^ flip)) 11 NONE

private theorem publish_count {m r base n flip}
    (field : loadWord m r 19#5 52=base) (node : read r 27#5=n) (sign : read r 6#5=flip)
    (bound : base<read r 21#5) (done : (n <<< (1:UInt32)) ^^^ flip ≠ NONE) :
    actionBlock image countPCs 52 94 m r = some (countReg r base n flip,writeWord m (r 20#5) base (n+1)) := by
  have safe := UInt32.not_le.mpr bound
  change (n <<< (1:UInt32)) ^^^ flip ≠ 0xffffffff at done
  unfold actionBlock
  rw [countDecode]
  simp (disch := decide) [guard,countOps,List.foldlM,applyAction,step,operand,holds,read_put,
    field,node,sign,safe,done,countReg,NONE]
  rfl

def visit (code : Array (BitVec 32)) (m : Memory) (r : Registers) := do
  let rd ← ARM64Probe.header code m r
  let pre ← block code m testPCs 8 27 rd
  let (r,m) ← actionBlock code (colPCs 27) 27 32 m pre
  let (r,m) ← actionBlock code (colPCs 32) 32 37 m r
  let (r,m) ← actionBlock code (colPCs 37) 37 42 m r
  let (r,m) ← actionBlock code bucketPCs 42 52 m r
  actionBlock code countPCs 52 94 m r

/-- The allocated diagram geometry supplies every checked array index. The
descriptor and arena are separate so a prior store cannot alter a later
descriptor load. All byte memory after the visit is described by five W stores. -/
theorem visit_publishes {l a m r h hash} (live : ARM64Probe.Live l a m r h hash)
    (view : ARM64Exhaust.View l a m r) (desc : ARM64Hit.Descriptors l m r)
    (g : Geometry l) (space : l.total.toNat≤a.size) (len : (read r 21#5).toNat=a.size)
    (arenaFits : (r 20#5).toNat+a.size*4≤2^64) (layoutFits : (r 19#5).toNat+56≤2^64)
    (apart : (r 19#5).toNat+56≤(r 20#5).toNat ∨ (r 20#5).toNat+a.size*4≤(r 19#5).toNat)
    (empty : entry l a h=0) (room : count l a<l.cap) (bit : read r 6#5≤1) :
    let n := count l a
    let ws := insertion l n h (read r 3#5) (read r 7#5) (read r 22#5) hash
    ∃ endRegs, visit image m r=some (endRegs,bytes (r 20#5).toNat m ws) ∧
      read endRegs 25#5=(n <<< (1:UInt32)) ^^^ read r 6#5 ∧
      endRegs 28#5=r 28#5 ∧ endRegs 29#5=r 29#5 ∧ endRegs 30#5=r 30#5 := by
  let n := count l a
  let ws := insertion l n h (read r 3#5) (read r 7#5) (read r 22#5) hash
  let mem (k : Nat) := bytes (r 20#5).toNat m (ws.take k)
  have size := ARM64Publication.insertion_bounded g space room live.index (read r 3#5) (read r 7#5) (read r 22#5) hash
  have fit (c : Cell) (v : c.valid l) : (c.addr l).toNat<a.size := Nat.lt_of_lt_of_le (g.cells c v) space
  have bound (c : Cell) (v : c.valid l) : c.addr l < read r 21#5 := UInt32.lt_iff_toNat_lt.mpr (len ▸ fit c v)
  have addr (mem' : Memory) (i v : UInt32) (ok : i.toNat<a.size) :
      writeWord mem' (r 20#5) i v = storeAt mem' (r 20#5).toNat i v := by
    unfold writeWord storeAt
    rw [Nat.mod_eq_of_lt (by omega)]
  have keep (k off : Nat) (small : off+4≤56) :
      loadWord (mem k) r 19#5 off = loadWord m r 19#5 off := by
    simp only [loadWord,Nat.mod_eq_of_lt (by omega : (r 19#5).toNat+off<2^64),read32]
    rw [ARM64Publication.load_outside m _ a.size _ _ (ws.take k)
      (fun w hw => size w (List.mem_of_mem_take hw)) (by omega)]
  have col (c : ARM64Hit.Column) : loadWord m r 19#5 c.off=c.base l := by
    have small : c.off≤12 := by cases c <;> decide
    exact ARM64Key.load_at _ _ _ _ _ (by omega) (desc c)
  let rd := ARM64Probe.loaded r l.unique_at (l.unique_at+h) 0
  let pre := prepared rd l n
  let rv := columnReg pre l.var_at n
  let rl := columnReg rv l.low_at n
  let rh := columnReg rl l.high_at n
  let rb := bucketReg rh l.unique_at h l.umask hash n
  let final := countReg rb l.state_at n (read r 6#5)
  have readSlot : ARM64Probe.header image m r=some rd := by
    simpa only [rd,empty] using ARM64Probe.load_header live
  have rdView : ARM64Exhaust.View l a m rd := ⟨view.state,view.capacity,view.countBound,view.flagBound,view.countWord⟩
  have test := test_run rdView (by simp [rd,ARM64Probe.loaded,read_put]) room
  have nd : read pre 27#5=n := by simp [pre,prepared,read_put]
  have atV := column (r:=pre) (m:=m) varDecode (by decide) (by decide) (col .var) nd
    (show read pre 3#5=read r 3#5 by rfl) (bound (.var n) room)
  change actionBlock image (colPCs 27) 27 32 m pre=some (rv,writeWord m (r 20#5) (l.var_at+n) (read r 3#5)) at atV
  rw [addr _ (l.var_at+n) _ (fit (.var n) room)] at atV
  have atL := column (r:=rv) (m:=mem 1) lowDecode (by decide) (by decide)
    ((keep 1 8 (by decide)).trans (col .low)) nd
    (show read rv 7#5=read r 7#5 by rfl) (bound (.low n) room)
  change actionBlock image (colPCs 32) 32 37 (mem 1) rv=some (rl,writeWord (mem 1) (r 20#5) (l.low_at+n) (read r 7#5)) at atL
  rw [addr _ (l.low_at+n) _ (fit (.low n) room)] at atL
  have atH := column (r:=rl) (m:=mem 2) highDecode (by decide) (by decide)
    ((keep 2 12 (by decide)).trans (col .high)) nd
    (show read rl 22#5=read r 22#5 by rfl) (bound (.high n) room)
  change actionBlock image (colPCs 37) 37 42 (mem 2) rl=some (rh,writeWord (mem 2) (r 20#5) (l.high_at+n) (read r 22#5)) at atH
  rw [addr _ (l.high_at+n) _ (fit (.high n) room)] at atH
  have atB := bucket (r:=rh) (m:=mem 3) ((keep 3 16 (by decide)).trans live.view.start)
    ((keep 3 20 (by decide)).trans live.view.mask) live.slot live.key nd (bound (.slot h) live.index)
  change actionBlock image bucketPCs 42 52 (mem 3) rh=some (rb,writeWord (mem 3) (r 20#5) (l.unique_at+h) (packed l.umask hash n)) at atB
  rw [addr _ (l.unique_at+h) _ (fit (.slot h) live.index)] at atB
  have atC := publish_count (r:=rb) (m:=mem 4) ((keep 4 52 (by decide)).trans view.state) nd
    (show read rb 6#5=read r 6#5 by rfl) view.countBound (ARM64Hit.finished_ne g room bit)
  change actionBlock image countPCs 52 94 (mem 4) rb=some (final,writeWord (mem 4) (r 20#5) l.state_at (n+1)) at atC
  rw [addr _ l.state_at _ (by simpa [Cell.addr,Oak.CNFEmission.STATE_COUNT] using fit .count trivial)] at atC
  change block image m testPCs 8 27 rd=some pre at test
  change actionBlock image _ _ _ m pre=some (rv,mem 1) at atV
  change actionBlock image _ _ _ (mem 1) rv=some (rl,mem 2) at atL
  change actionBlock image _ _ _ (mem 2) rl=some (rh,mem 3) at atH
  change actionBlock image _ _ _ (mem 3) rh=some (rb,mem 4) at atB
  change actionBlock image _ _ _ (mem 4) rb=some (final,bytes (r 20#5).toNat m ws) at atC
  refine ⟨final,?_,?_,rfl,rfl,rfl⟩
  · simp only [visit,readSlot,test,atV,atL,atH,atB,atC,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simp [final,countReg,read_put,n]

theorem source_exit {l a h v f lo hi key} (g : Geometry l) (empty : entry l a h=0)
    (room : count l a<l.cap) (bit : f≤1) (fuel : Nat) :
    let n := count l a
    Oak.CNFEmission.mk.loop1 l a v f lo hi key h NONE (fuel+2) =
      some (insertWords l a n h v lo hi (packed l.umask key n),h,(n <<< (1:UInt32)) ^^^ f) := by
  have e : a.getD (l.unique_at+h).toNat 0=0 := empty
  have noFull : ¬ l.cap ≤ a.getD (l.state_at+Oak.CNFEmission.STATE_COUNT).toNat 0 := UInt32.not_le.mpr room
  have done := ARM64Hit.finished_ne g room bit
  rw [Oak.CNFEmission.mk.loop1]
  simp only [e,beq_self_eq_true,if_true,noFull,decide_false,Bool.false_eq_true,if_false,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  rw [Oak.CNFEmission.mk.loop1]
  simp only [show a.getD (l.state_at+Oak.CNFEmission.STATE_COUNT).toNat 0 = count l a from rfl,
    beq_eq_false_iff_ne.mpr done,Bool.false_eq_true,if_false,Option.pure_def]
  rfl

def returning (origin : BitVec 64) (k : Nat) (input : ARM64Entry.State) (loopCode := image) :=
  ARM64Exhaust.returningVia visit origin k input loopCode

/-- Starting at the official ABI symbol, arbitrary occupied misses followed
by an empty bucket with free capacity allocate the normalized triple. The
five physical stores give the complete source array. Every other caller byte
outside the ABI spills is unchanged, and the return restores SP and X19–X30.
The native code and ordinary little-endian memory are assumed accessible. -/
theorem abi_insert {l a m b r k last} (origin : BitVec 64) (p : ARM64Entry.Inputs l a m b r)
    (fields : ARM64Exhaust.Fields l m b r) (g : Geometry l) (space : l.total.toNat≤a.size)
    (separate : (r 0#5).toNat+56≤(r 1#5).toNat ∨ (r 1#5).toNat+a.size*4≤(r 0#5).toNat)
    (aligned : b%16=0) (frameRoom : b+80<2^64) (different : read r 4#5≠read r 5#5)
    (path : let q := ARM64Entry.keyState origin ⟨r,b+80,m,0⟩
            ARM64Miss.Rejections l a (ARM64Key.key q) (read r 3#5) (ARM64Key.low q) (ARM64Key.high q)
              k (ARM64Key.key q &&& l.umask) last)
    (empty : entry l a last=0) (room : count l a<l.cap) (fuel : Nat) :
    let q := ARM64Entry.keyState origin ⟨r,b+80,m,0⟩
    let n := count l a
    let ws := insertion l n last (read r 3#5) (ARM64Key.low q) (ARM64Key.high q) (ARM64Key.key q)
    let arena := insertWords l a n last (read r 3#5) (ARM64Key.low q) (ARM64Key.high q)
      (packed l.umask (ARM64Key.key q) n)
    let edge := (n <<< (1:UInt32)) ^^^ ARM64Key.flip q
    let ptr := (r 1#5).toNat
    (∃ out, returning origin k ⟨r,b+80,m,0⟩=some out ∧
      out.regs 0#5=edge.toBitVec.zeroExtend 64 ∧ out.sp=b+80 ∧
      (origin+60+BitVec.ofNat 64 ARM64Hit.tailOffset)+out.pc=r 30#5 ∧
      (∀ q : Reg, 19≤q.toNat → q.toNat≤30 → out.regs q=r q) ∧
      out.mem=bytes ptr (ARM64Entry.saved m b r) ws ∧ Represents out.mem ptr arena ∧
      (∀ addr, addr<b ∨ b+72≤addr →
        (∀ w ∈ ws, addr<ptr+w.1.toNat*4 ∨ ptr+w.1.toNat*4+4≤addr) → out.mem addr=m addr)) ∧
    Oak.CNFEmission.mk l a (read r 3#5) (read r 4#5) (read r 5#5) (fuel+2+k)=some (edge,arena) := by
  let mem := ARM64Entry.saved m b r
  let s := ARM64Entry.keyState origin ⟨ARM64Entry.homes r,b,mem,60⟩
  let q := ARM64Entry.keyState origin ⟨r,b+80,m,0⟩
  let n := count l a
  let ws := insertion l n last (read r 3#5) (ARM64Key.low q) (ARM64Key.high q) (ARM64Key.key q)
  let finalMem := bytes (r 1#5).toNat mem ws
  have bsp : s.sp.toNat=b := by change b%(2^64)=b; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨phys,desc⟩ := ARM64Entry.physical_homes p origin
  obtain ⟨start,atSlot,setup,probes,h,live⟩ := ARM64Exhaust.reach s phys desc g space path
  have pointer : atSlot 20#5=r 1#5 := h.arena
  have descriptor : atSlot 19#5=r 0#5 := h.descriptor
  have length : read atSlot 21#5=read r 2#5 := h.length.trans (by
    simp [s,ARM64Entry.keyState,ARM64Entry.homes,ARM64Key.read,Oak.AArch64BitwiseFunction.readW,
      Oak.AArch64BitwiseFunction.writeW,Oak.AArch64SpillMemory.writeReg,
      BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)])
  have atDesc : ARM64Hit.Descriptors l mem atSlot := fun c => by
    simpa only [h.descriptor] using desc c
  have bit : ARM64Key.flip q≤1 := UInt32.and_le_right
  have fit : ARM64Publication.bounded ws a.size := ARM64Publication.insertion_bounded g space room live.index _ _ _ _
  obtain ⟨endRegs,stores,result,x28,x29,x30⟩ := visit_publishes live
    (ARM64Exhaust.view_after p fields g space pointer descriptor length) atDesc g space (length ▸ p.length)
    (pointer ▸ p.spanFits) (descriptor ▸ fields.fits) (descriptor ▸ pointer ▸ separate)
    empty room (h.sign ▸ bit)
  have visited : visit image mem atSlot=some (endRegs,finalMem) := by
    simp only [pointer,h.var,h.low,h.high] at stores
    exact stores
  obtain ⟨out,tail,value,sp,ret,frame,reloaded,rest28,rest29,rest30⟩ :=
    ARM64Hit.epilogue_restores (s.pc+BitVec.ofNat 64 ARM64Hit.tailOffset) finalMem b endRegs aligned frameRoom
  have slots (i : Nat) (valid : i<9) : out.regs (BitVec.ofNat 5 (19+i))=r (BitVec.ofNat 5 (19+i)) := by
    rw [reloaded i valid]
    unfold finalMem
    rw [ARM64Publication.load_outside _ _ a.size _ _ _ fit (by have := p.spanApart; omega)]
    exact ARM64Entry.load_saved m b r valid
  have regs := ARM64Exhaust.restored_registers slots (rest28.trans (x28.trans h.x28))
    (rest29.trans (x29.trans h.x29)) (rest30.trans (x30.trans h.link))
  have edge : read endRegs 25#5=(n <<< (1:UInt32)) ^^^ ARM64Key.flip q := by rw [result,h.sign]; rfl
  refine ⟨⟨out,?_,value.trans (congrArg (fun x : UInt32 => x.toBitVec.zeroExtend 64) edge),sp,
    ret.trans (x30.trans h.link),regs,frame,?_,?_⟩,?_⟩
  · simp only [returning,ARM64Exhaust.returningVia,ARM64Entry.entry_branch _ _ _ _ aligned frameRoom,
      if_neg different,Option.bind_eq_bind,Option.bind_some]
    change (do let first ← ARM64Probe.keyHeader mem s
               let cur ← ARM64Miss.rounds image mem k first
               let (endRegs,m) ← visit image mem cur
               ARM64Hit.epilogue image (s.pc+BitVec.ofNat 64 ARM64Hit.tailOffset) m s.sp.toNat endRegs) = _
    change ARM64Probe.keyHeader mem s=some start at setup
    change ARM64Miss.rounds image mem k start=some atSlot at probes
    simp only [setup,Option.bind_eq_bind,Option.bind_some,probes,visited,bsp]
    exact tail
  · have repr := ARM64Publication.represents (ARM64Entry.saved_represents b r p.represented p.spanApart) ws fit
    rw [show ws=insertion l n last (read r 3#5) (ARM64Key.low q) (ARM64Key.high q) (ARM64Key.key q) from rfl,
      ARM64Publication.insertion_words] at repr
    exact frame ▸ repr
  · intro addr stack away
    exact frame ▸ (ARM64Publication.byte_outside mem _ addr ws away).trans (ARM64Entry.saved_outside m b r addr stack)
  · apply ARM64Hit.source_finish different
    exact (ARM64Miss.mixed_source path _ (fuel+2)).trans (source_exit g empty room bit fuel)

end Oak.BDDUnique.ARM64Insert
