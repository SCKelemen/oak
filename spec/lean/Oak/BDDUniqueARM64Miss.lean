import Oak.BDDUniqueARM64Hit

/-! Full occupied-bucket rejection in native `mk`. Once the fingerprint
passes, each actual node-field branch either falls through to the next load or
jumps directly to word 90. The successor arithmetic and back edge are shared
by all four rejection paths. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Miss
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)
open Oak.CNFEmission (Layout NONE)
open ARM64Key (Reg read put raw_put read_put loadWord Physical)
open ARM64Probe (Op walk block decoded step operand holds image load_put_other Frame Live successor)
open ARM64Hit (Column NodeView Match)

def dispatch (code : Array (BitVec 32)) (mem : Memory) (r : Registers) :=
  walk code mem ARM64Hit.occupiedPCs 8 r
private theorem dispatch_run {mem : Memory} {r : Registers} {e mask hash : UInt32}
    (bucket : read r 26#5 = e) (live : e ≠ 0) (tag : read r 24#5 = hash)
    (field : loadWord mem r 19#5 20 = mask) :
    dispatch image mem r = some (if mask < (e ^^^ hash) then 90 else 66,ARM64Hit.selected r mask e hash) := by
  unfold dispatch walk
  rw [ARM64Hit.occupiedDecode]
  simp (disch := decide) [guard,ARM64Hit.occupiedOps,List.foldlM,step,operand,holds,ARM64Hit.selected,
    read_put,bucket,live,tag,field]

def compareAt (code : Array (BitVec 32)) (mem : Memory) (p : Nat) (s : Nat × Registers) := do
  if s.1=90 then return s
  guard (s.1=p)
  walk code mem (ARM64Hit.fieldPCs p) p s.2

private theorem compare_run {r : Registers} {mem : Memory} {p off : Nat} {w : Reg} {base n actual : UInt32}
    (ops : decoded image (ARM64Hit.fieldPCs p) = some (ARM64Hit.fieldOps p off w))
    (place : p ≠ 90) (other : w ≠ 12#5) (real : w ≠ 31#5)
    (node : read r 27#5 = n) (field : loadWord mem r 19#5 off = base)
    (bound : base+n < read r 21#5) (cell : loadWord mem r 20#5 ((base+n).toNat*4) = actual) :
    compareAt image mem p (p,r) = some (if actual=read r w then p+7 else 90, ARM64Hit.checked r base n actual) := by
  have safe := UInt32.not_le.mpr bound
  unfold compareAt walk
  rw [ops]
  simp (disch := decide) [guard,ARM64Hit.fieldOps,List.foldlM,step,operand,holds,read_put,load_put_other,
    place,node,field,safe,cell,other,real,ARM64Hit.checked,-UInt32.toNat_add]

private theorem compared (code : Array (BitVec 32)) (mem : Memory) (p : Nat) (r : Registers) :
    compareAt code mem p (90,r) = some (90,r) := rfl

def nextPCs := [90,91,92,93]
private def nextOps : List (Nat × Op) :=
  [(90,.add 12 23 (.literal 1)),(91,.field 11 19 20),(92,.mask 23 12 11),(93,.jump 0)]
private theorem nextDecode : decoded image nextPCs = some nextOps := by decide +kernel
private def resumed (r : Registers) (h mask : UInt32) :=
  put (put (put r 12 (h+1)) 11 mask) 23 ((h+1) &&& mask)
def advance (code : Array (BitVec 32)) (mem : Memory) (s : Nat × Registers) := do
  guard (s.1=90)
  block code mem nextPCs 90 0 s.2
private theorem advance_run {r : Registers} {mem : Memory} {h mask : UInt32}
    (slot : read r 23#5=h) (field : loadWord mem r 19#5 20=mask) :
    advance image mem (90,r) = some (resumed r h mask) := by
  unfold advance block walk
  rw [nextDecode]
  simp (disch := decide) [guard,nextOps,List.foldlM,step,operand,holds,read_put,load_put_other,slot,field,resumed]

/-- One complete rejecting native round. Its branch results choose the loads;
a successful triple comparison leaves the rejection path, as does a trap. -/
def round (code : Array (BitVec 32)) (mem : Memory) (r : Registers) := do
  let loaded ← ARM64Probe.header code mem r
  let state ← dispatch code mem loaded
  let state ← compareAt code mem 66 state
  let state ← compareAt code mem 73 state
  let state ← compareAt code mem 80 state
  advance code mem state

private def Scratch (r out : Registers) :=
  ∀ q : Reg, q ∉ ([11,12,26,27] : List Reg) → out q = r q
private theorem Scratch.put {r out} (f : Scratch r out) (d : Reg) (v : UInt32)
    (scratch : d ∈ ([11,12,26,27] : List Reg)) : Scratch r (put out d v) := by
  intro q keep; have apart : q ≠ d := by rintro rfl; exact keep scratch
  simpa only [raw_put,apart,and_false,if_false] using f q keep
private theorem Scratch.readAt {r out} (f : Scratch r out) (q : Reg) (keep : q ∉ ([11,12,26,27] : List Reg)) :
    read out q = read r q := by simp only [ARM64Key.read,Oak.AArch64BitwiseFunction.readW,f q keep]
private theorem Scratch.frame {r out} (f : Scratch r out) : Frame r out := by
  intro q keep; apply f
  revert keep; exact (by decide +kernel : ∀ q : Reg, q ∈ ([3,6,7,19,20,21,22,28,29,30]:List Reg) →
    q ∉ ([11,12,26,27]:List Reg)) q
private theorem Scratch.check {r out} (f : Scratch r out) (base n word : UInt32) :
    Scratch r (ARM64Hit.checked out base n word) :=
  ((f.put 12 _ (by decide)).put 12 _ (by decide)).put 12 _ (by decide)

private theorem again {l a mem r out h hash} (s : Live l a mem r h hash) (f : Scratch r out) :
    ∃ next, advance image mem (90,out) = some next ∧ Live l a mem next (successor l h) hash ∧ Frame r next := by
  have mask : loadWord mem out 19#5 20=l.umask := by simpa only [loadWord,f 19#5 (by decide)] using s.view.mask
  have fr := f.frame
  let t := resumed out h l.umask
  have g : Frame r t := ((fr.put 12 _ (by decide)).put 11 _ (by decide)).put 23 _ (by decide)
  refine ⟨t,advance_run ((f.readAt _ (by decide)).trans s.slot) mask,
    ⟨s.view.frame (g _ (by decide)) (g _ (by decide)) (g.readAt _ (by decide)),UInt32.and_le_right,?_,?_,?_⟩,g⟩
  · simp [t,resumed,successor,read_put]
  · simpa [t,resumed,read_put] using (f.readAt 24#5 (by decide)).trans s.key
  · simpa [t,resumed,read_put] using (f.readAt 25#5 (by decide)).trans s.pending

/-- The source guard fails at least one of its four comparisons. A real occupied
node is required only when its matching tag makes its node descriptor observable. -/
structure Miss (l : Layout) (a : Array UInt32) (h hash v lo hi : UInt32) : Prop where
  occupied : entry l a h ≠ 0
  valid : (entry l a h ^^^ hash) ≤ l.umask → (entry l a h &&& l.umask) < l.cap
  fails : ¬ ((entry l a h ^^^ hash) ≤ l.umask ∧
    readCell l a (.var (entry l a h &&& l.umask)) = v ∧ readCell l a (.low (entry l a h &&& l.umask)) = lo ∧
    readCell l a (.high (entry l a h &&& l.umask)) = hi)

/-- The guarded source branch and native branch target agree. The candidate
index and live input registers are ready for a further iteration. -/
theorem round_preserves {l a mem r h hash} (live : Live l a mem r h hash)
    (miss : Miss l a h hash (read r 3#5) (read r 7#5) (read r 22#5))
    (nodes : ∀ n : UInt32, n<l.cap → NodeView l a mem r n) :
    ∃ out, round image mem r = some out ∧ Live l a mem out (successor l h) hash ∧ Frame r out := by
  let e := entry l a h
  let n := e &&& l.umask
  let rd := ARM64Probe.loaded r l.unique_at (l.unique_at+h) e
  let s := ARM64Hit.selected rd l.umask e hash
  have loaded : ARM64Probe.header image mem r = some rd := ARM64Probe.load_header live
  have id : Scratch r r := fun _ _ => rfl
  have f : Scratch r rd := (((id.put 11 _ (by decide)).put 11 _ (by decide)).put 11 _ (by decide)).put 26 _ (by decide)
  have keep : Scratch r s := ((f.put 11 _ (by decide)).put 27 _ (by decide)).put 12 _ (by decide)
  have sel : dispatch image mem rd = some (if l.umask < (e ^^^ hash) then 90 else 66,s) :=
    dispatch_run (by simp [rd,ARM64Probe.loaded,read_put]) miss.occupied ((f.readAt _ (by decide)).trans live.key)
      (by simpa only [loadWord,f 19#5 (by decide)] using live.view.mask)
  unfold round
  rw [loaded]
  simp only [Option.bind_eq_bind,Option.bind_some,sel]
  by_cases reject : l.umask < (e ^^^ hash)
  · simpa only [if_pos reject,compared,Option.bind_some] using again live keep
  have tag := UInt32.not_lt.mp reject
  have view := nodes n (miss.valid tag)
  let var := readCell l a (.var n)
  let lo := readCell l a (.low n)
  let hi := readCell l a (.high n)
  let sv := ARM64Hit.checked s l.var_at n var
  let sl := ARM64Hit.checked sv l.low_at n lo
  let sh := ARM64Hit.checked sl l.high_at n hi
  have kV : Scratch r sv := keep.check _ _ _
  have kL : Scratch r sl := kV.check _ _ _
  have kH : Scratch r sh := kL.check _ _ _
  have node : read s 27#5 = n := by simp [s,ARM64Hit.selected,read_put,n]
  have nextNode {out : Registers} (nd : read out 27#5 = n) (base word : UInt32) :
      read (ARM64Hit.checked out base n word) 27#5 = n := by simp [ARM64Hit.checked,read_put,nd]
  have check {out : Registers} (k : Scratch r out) (nd : read out 27#5=n) (p : Nat) (c : Column)
      (here : p≠90) (ops : decoded image (ARM64Hit.fieldPCs p) = some (ARM64Hit.fieldOps p c.off c.expected)) :
      compareAt image mem p (p,out) = some
        (if readCell l a (c.cell n) = read r c.expected then p+7 else 90,
         ARM64Hit.checked out (c.base l) n (readCell l a (c.cell n))) := by
    rw [← k.readAt c.expected (by cases c <;> decide)]
    apply compare_run ops here (by cases c <;> decide) (by cases c <;> decide) nd
    · simpa only [loadWord,k 19#5 (by decide)] using view.descriptor c
    · simpa only [k.readAt 21#5 (by decide)] using view.bound c
    · simpa only [loadWord,k 20#5 (by decide)] using view.word c
  have vr : compareAt image mem 66 (66,s) = some (if var = read r 3#5 then 73 else 90,sv) :=
    check keep node 66 .var (by decide) ARM64Hit.varDecode
  have lr : compareAt image mem 73 (73,sv) = some (if lo = read r 7#5 then 80 else 90,sl) :=
    check kV (nextNode node _ _) 73 .low (by decide) ARM64Hit.lowDecode
  have hr : compareAt image mem 80 (80,sl) = some (if hi = read r 22#5 then 87 else 90,sh) :=
    check kL (nextNode (nextNode node _ _) _ _) 80 .high (by decide) ARM64Hit.highDecode
  simp only [if_neg reject,vr,Option.bind_some]
  by_cases v : var = read r 3#5
  · simp only [if_pos v,lr,Option.bind_some]
    by_cases low : lo = read r 7#5
    · have high : hi ≠ read r 22#5 := fun eq => miss.fails ⟨tag,v,low,eq⟩
      simpa only [if_pos low,hr,Option.bind_some,if_neg high] using again live kH
    · simpa only [if_neg low,compared,Option.bind_some] using again live kL
  · simpa only [if_neg v,compared,Option.bind_some] using again live kV

/-- The represented table gives an occupied, allocated candidate. A different
triple in that original node suffices for a rejection for every query hash. -/
theorem Miss.of_state {l old a h hash v lo hi} (s : Oak.BDDUnique.State l old a)
    (idx : h≤l.umask) (occupied : entry l old h ≠ 0)
    (different : ¬ (readCell l old (.var (entry l old h-1))=v ∧
      readCell l old (.low (entry l old h-1))=lo ∧ readCell l old (.high (entry l old h-1))=hi)) :
    Miss l a h hash v lo hi := by
  obtain ⟨enc,fit,var,low,high⟩ := s.occupied idx occupied
  have same := (split l.umask (nodeHash l old (entry l old h-1)) (entry l old h-1) fit).1
  rw [←enc] at same
  have slot := s.slots h idx
  rw [if_neg occupied] at slot
  refine ⟨mt (s.empty idx).mp occupied,fun _ => same ▸ slot.2.2.1,?_⟩
  rintro ⟨_,v,x,y⟩
  rw [same,var] at v
  rw [same,low] at x
  rw [same,high] at y
  exact different ⟨v,x,y⟩

theorem source_round {l a v flip lo hi hash h} (miss : Miss l a h hash v lo hi) (fuel : Nat) :
    Oak.CNFEmission.mk.loop1 l a v flip lo hi hash h NONE (fuel+1) =
      Oak.CNFEmission.mk.loop1 l a v flip lo hi hash (successor l h) NONE fuel := by
  let n := entry l a h &&& l.umask
  have e : a.getD (l.unique_at+h).toNat 0 = entry l a h := rfl
  have pass : ((((decide ((entry l a h ^^^ hash) ≤ l.umask)) &&
      (a.getD (l.var_at+n).toNat 0 == v)) && (a.getD (l.low_at+n).toNat 0 == lo)) &&
      (a.getD (l.high_at+n).toNat 0 == hi)) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at all
    obtain ⟨⟨⟨finger,mv⟩,ml⟩,mh⟩ := all
    exact miss.fails ⟨finger,mv,ml,mh⟩
  rw [Oak.CNFEmission.mk.loop1]
  simp only [e,beq_self_eq_true,if_true,beq_eq_false_iff_ne.mpr miss.occupied,Bool.false_eq_true,
    if_false,← show n = entry l a h &&& l.umask from rfl,pass,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some,successor]
/-- A finite run of arbitrarily mixed occupied-bucket rejections. Neither the
premise nor its length chooses which native comparison rejects a bucket. -/
inductive Rejections (l : Layout) (a : Array UInt32) (hash v lo hi : UInt32) : Nat → UInt32 → UInt32 → Prop where
  | stop (h) : Rejections l a hash v lo hi 0 h h
  | next {h last k} (miss : Miss l a h hash v lo hi)
      (rest : Rejections l a hash v lo hi k (successor l h) last) : Rejections l a hash v lo hi (k+1) h last

def rounds (code : Array (BitVec 32)) (mem : Memory) : Nat → Registers → Option Registers
  | 0,r => some r
  | k+1,r => do let next ← round code mem r; rounds code mem k next

theorem mixed_run {l a hash v lo hi k h last mem r} (path : Rejections l a hash v lo hi k h last)
    (live : Live l a mem r h hash) (var : read r 3#5=v) (low : read r 7#5=lo) (high : read r 22#5=hi)
    (nodes : ∀ n : UInt32, n<l.cap → NodeView l a mem r n) :
    ∃ out, rounds image mem k r = some out ∧ Live l a mem out last hash ∧ Frame r out := by
  induction path generalizing r with
  | stop => exact ⟨r,rfl,live,fun _ _ => rfl⟩
  | next miss _ ih =>
    have atR := miss
    rw [← var,← low,← high] at atR
    obtain ⟨next,run,ready,fr⟩ := round_preserves live atR nodes
    obtain ⟨out,finish,reached,fr'⟩ := ih ready ((fr.readAt _ (by decide)).trans var)
      ((fr.readAt _ (by decide)).trans low) ((fr.readAt _ (by decide)).trans high)
      (fun n valid => ARM64Hit.node_frame fr (nodes n valid))
    exact ⟨out,by simp only [rounds,run,Option.bind_eq_bind,Option.bind_some,finish],reached,
      fun q keep => (fr' q keep).trans (fr q keep)⟩

theorem mixed_source {l a hash v lo hi k h last} (path : Rejections l a hash v lo hi k h last)
    (flip : UInt32) (fuel : Nat) :
    Oak.CNFEmission.mk.loop1 l a v flip lo hi hash h NONE (fuel+k) =
      Oak.CNFEmission.mk.loop1 l a v flip lo hi hash last NONE fuel := by
  induction path with
  | stop => rfl
  | next miss _ ih => rw [Nat.add_succ,source_round miss,ih]

def homeReturning (rejected : Nat) (mem : Memory) (s : ARM64Key.State) := do
  let r ← ARM64Probe.keyHeader mem s
  let next ← rounds image mem rejected r
  ARM64Hit.returning image mem (s.pc + BitVec.ofNat 64 ARM64Hit.tailOffset) s.sp.toNat next

/-- The selected native code returns the same edge as the extracted Oak `mk`
when arbitrary occupied misses lead to an existing normalized node. Each field
read is bounded by the represented arena, all rejected rounds conserve memory,
and the successful return consumes its real stack frame and link. -/
theorem home_hit {l a mem k last} (s : ARM64Key.State) (p : Physical l a s mem)
    (desc : ARM64Hit.Descriptors l mem s.regs) (g : Geometry l) (space : l.total.toNat ≤ a.size)
    (different : read s.regs 4#5 ≠ read s.regs 5#5)
    (misses : Rejections l a (ARM64Key.key s) (read s.regs 3#5) (ARM64Key.low s) (ARM64Key.high s)
      k (ARM64Key.key s &&& l.umask) last)
    (hit : Match l a last (ARM64Key.key s) (read s.regs 3#5) (ARM64Key.low s) (ARM64Key.high s))
    (aligned : s.sp.toNat%16=0) (room : s.sp.toNat+80<2^64) (fuel : Nat) :
    let edge := ((entry l a last &&& l.umask) <<< (1:UInt32)) ^^^ ARM64Key.flip s
    (∃ out, homeReturning k mem s = some out ∧ out.regs 0#5 = edge.toBitVec.zeroExtend 64 ∧
      out.sp = s.sp.toNat+80 ∧ (s.pc + BitVec.ofNat 64 ARM64Hit.tailOffset)+out.pc = s.regs 30#5 ∧ out.mem=mem ∧
      ARM64Hit.Reloaded mem s.sp.toNat s.regs out.regs) ∧
    Oak.CNFEmission.mk l a (read s.regs 3#5) (read s.regs 4#5) (read s.regs 5#5) (fuel+2+k) = some (edge,a) := by
  obtain ⟨start,setup,homes,live⟩ := ARM64Probe.home_homes s (ARM64Probe.View.physical p g space)
  have allNodes (n : UInt32) (valid : n<l.cap) : NodeView l a mem start n := by
    have here := NodeView.physical p desc g space valid
    exact ⟨by simpa only [loadWord,homes.descriptor] using here.descriptor,
      by simpa only [homes.length] using here.bound,by simpa only [loadWord,homes.arena] using here.word⟩
  obtain ⟨r,skips,reached,fr⟩ := mixed_run misses live homes.var homes.low homes.high allNodes
  obtain ⟨native,loop⟩ := ARM64Hit.finish_homes s (ARM64Hit.next_homes homes fr) reached p desc g space hit aligned room fuel
  refine ⟨?_,ARM64Hit.source_finish different ((mixed_source misses _ (fuel+2)).trans loop)⟩
  simpa only [homeReturning,setup,skips,Option.bind_eq_bind,Option.bind_some] using native

end Oak.BDDUnique.ARM64Miss
