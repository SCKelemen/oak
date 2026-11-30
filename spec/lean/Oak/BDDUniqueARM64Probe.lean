import Oak.BDDUniqueARM64Key

/-! The occupied, mismatching fingerprint path of the emitted ARM64 interner.
Word PCs are relative to the loop header. CMP and its immediately following
B.cond are decoded together. Each transition checks its actual destination
before the next fetch. The projection observes ordinary no-fault loads and
registers. All instructions on this path leave the arena unchanged. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Probe
open Oak.AArch64BitwiseFunction (Registers)
open Oak.AArch64SpillMemory (Memory)
open Oak.CNFEmission (Layout NONE)
open ARM64Key (Reg read put read_put raw_put loadWord load_at Physical loopWords)

private inductive Condition where | ne | hs | hi deriving DecidableEq
private inductive Operand where | word (r : Reg) | literal (v : UInt32) deriving DecidableEq
private inductive Op where
  | field (d base : Reg) (off : Nat)
  | indexed (d base i : Reg)
  | mask (d a b : Reg)
  | xor (d a b : Reg)
  | allOnes (d : Reg)
  | add (d a : Reg) (b : Operand)
  | branch (a : Reg) (b : Operand) (cond : Condition) (target : Nat)
  | jump (target : Nat)
  deriving DecidableEq

private def operand (b : Operand) (r : Registers) := match b with
  | .word n => read r n | .literal v => v

private def holds (cc : Condition) (a b : UInt32) : Bool := match cc with
  | .ne => a != b | .hs => decide (b ≤ a) | .hi => decide (b < a)

private def destination (pc : Nat) (displacement : Int) : Option Nat :=
  (Int.ofNat pc + displacement).toNat?

private def decodeAt (image : Array (BitVec 32)) (pc : Nat) : Option Op := do
  let w ← image[pc]?
  let d := w.extractLsb' 0 5
  let a := w.extractLsb' 5 5
  let b := w.extractLsb' 16 5
  let imm := UInt32.ofNat (w.extractLsb' 10 12).toNat
  let cmpReg := w &&& 0xffe0fc1f == 0x6b00001f
  if cmpReg || (w &&& 0xffc0001f == 0x7100001f && a != 31#5) then
    let br ← image[pc+1]?
    let tag := br &&& 0xff00001f
    let cc ← if tag=0x54000001 then some .ne else if tag=0x54000002 then some .hs
      else if tag=0x54000008 then some .hi else none
    return .branch a (if cmpReg then .word b else .literal imm) cc
      (← destination (pc+1) (br.extractLsb' 5 19).toInt)
  else if w &&& 0xfc000000 = 0x14000000 then
    return .jump (← destination pc (w.extractLsb' 0 26).toInt)
  else if w &&& 0xffc00000 = 0xb9400000 ∧ a ≠ 31 then return .field d a (imm.toNat * 4)
  else if w &&& 0xffe0fc00 = 0xb8605800 ∧ a ≠ 31 then return .indexed d a b
  else if w &&& 0xffe0fc00 = 0x0a000000 then return .mask d a b
  else if w &&& 0xffe0fc00 = 0x4a000000 then return .xor d a b
  else if w &&& 0xffffffe0 = 0x12800000 then return .allOnes d
  else if w &&& 0xffe0fc00 = 0x0b000000 then return .add d a (.word b)
  -- In ADD-immediate register 31 denotes SP. This path uses ordinary registers.
  else if w &&& 0xffc00000 = 0x11000000 ∧ a ≠ 31 ∧ d ≠ 31 then return .add d a (.literal imm)
  else none

private def step (mem : Memory) (pc : Nat) (r : Registers) : Op → Nat × Registers
  | .field d b off => (pc+1, put r d (loadWord mem r b off))
  | .indexed d b i => (pc+1, put r d (loadWord mem r b ((read r i).toNat*4)))
  | .mask d a b => (pc+1, put r d (read r a &&& read r b))
  | .xor d a b => (pc+1, put r d (read r a ^^^ read r b))
  | .allOnes d => (pc+1, put r d 0xffffffff)
  | .add d a b => (pc+1, put r d (read r a + operand b r))
  | .branch a b cc target => (if holds cc (read r a) (operand b r) then target else pc+2, r)
  | .jump target => (target,r)

private def decoded (image : Array (BitVec 32)) (addresses : List Nat) :=
  addresses.mapM fun pc => (decodeAt image pc).map (fun op => (pc,op))

-- The two public projections check the endpoint as well as all interior edges.
private def block (image : Array (BitVec 32)) (mem : Memory) (pcs : List Nat)
    (start stop : Nat) (r : Registers) : Option Registers := do
  let ops ← decoded image pcs
  let (pc, out) ← ops.foldlM (fun (pc,r) (place,op) => do
    guard (pc = place)
    pure (step mem pc r op)) (start,r)
  guard (pc = stop)
  return out

private def headerPCs := [0,1,3,4,5,7]
private def rejectPCs := [8,64,65,66,67,93,94,95,96]

def header (image : Array (BitVec 32)) (mem : Memory) (r : Registers) :=
  block image mem headerPCs 0 8 r
def reject (image : Array (BitVec 32)) (mem : Memory) (r : Registers) :=
  block image mem rejectPCs 8 0 r

def image := loopWords.toArray

private def headerOps : List (Nat × Op) :=
  [(0,.allOnes 11),(1,.branch 25 (.word 11) .ne 97),(3,.field 11 19 16),
   (4,.add 11 11 (.word 23)),(5,.branch 11 (.word 21) .hs 107),(7,.indexed 26 20 11)]
private def rejectOps : List (Nat × Op) :=
  [(8,.branch 26 (.literal 0) .ne 64),(64,.field 10 19 20),(65,.mask 27 26 10),
   (66,.xor 12 26 24),(67,.branch 12 (.word 10) .hi 93),(93,.add 12 23 (.literal 1)),
   (94,.field 10 19 20),(95,.mask 23 12 10),(96,.jump 0)]

private theorem headerDecode : decoded image headerPCs = some headerOps := by decide +kernel
private theorem rejectDecode : decoded image rejectPCs = some rejectOps := by decide +kernel


private theorem load_put_other (mem : Memory) (r : Registers) (base d : Reg) (off : Nat) (v : UInt32)
    (apart : base ≠ d) : loadWord mem (put r d v) base off = loadWord mem r base off := by
  simp only [loadWord,raw_put]
  rw [if_neg (fun h => apart h.2)]

/-- Exactly the represented words needed in a probing round. -/
structure View (l : Layout) (arena : Array UInt32) (mem : Memory) (r : Registers) : Prop where
  mask : loadWord mem r 19#5 20 = l.umask
  start : loadWord mem r 19#5 16 = l.unique_at
  bound : ∀ h : UInt32, h ≤ l.umask → l.unique_at+h < read r 21#5
  cell : ∀ h : UInt32, h ≤ l.umask →
    loadWord mem r 20#5 ((l.unique_at+h).toNat*4) = entry l arena h

theorem View.physical {l : Layout} {arena : Array UInt32} {s : ARM64Key.State} {mem : Memory}
    (p : Physical l arena s mem) (g : Geometry l) (space : l.total.toNat ≤ arena.size) :
    View l arena mem s.regs := by
  have valid (h : UInt32) (idx : h ≤ l.umask) : (l.unique_at+h).toNat < arena.size :=
    Nat.lt_of_lt_of_le (g.cells (.slot h) idx) space
  refine ⟨load_at _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 20<24) _) p.layoutFits) p.mask,
    load_at _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 16<24) _) p.layoutFits) p.start,
    fun h idx => UInt32.lt_iff_toNat_lt.mpr (p.length ▸ valid h idx),?_⟩
  intro h idx
  have scaled := Nat.mul_lt_mul_of_pos_right (valid h idx) (by decide : 0<4)
  exact load_at mem s.regs 20 ((l.unique_at+h).toNat*4) (arena.getD (l.unique_at+h).toNat 0)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left scaled _) p.spanFits) (p.represented _ (valid h idx))

private theorem View.frame {l arena mem r out} (v : View l arena mem r)
    (d : out 19#5 = r 19#5) (a : out 20#5 = r 20#5) (n : read out 21#5 = read r 21#5) :
    View l arena mem out := by
  exact ⟨by simpa only [loadWord,d] using v.mask, by simpa only [loadWord,d] using v.start,
    fun h hi => n ▸ v.bound h hi, fun h hi => by simpa only [loadWord,a] using v.cell h hi⟩

/-- At the loop header W25 is the pending sentinel. Caller-saved upper halves
and all scratch registers are unrestricted. -/
structure Live (l : Layout) (arena : Array UInt32) (mem : Memory) (r : Registers) (h hash : UInt32) : Prop where
  view : View l arena mem r
  index : h ≤ l.umask
  slot : read r 23#5 = h
  key : read r 24#5 = hash
  pending : read r 25#5 = NONE

private def loaded (r : Registers) (base i e : UInt32) :=
  put (put (put (put r 11 0xffffffff) 11 base) 11 i) 26 e

private def advanced (r : Registers) (mask e hash h : UInt32) :=
  let r := put r 10 mask
  let r := put r 27 (e &&& mask)
  let r := put r 12 (e ^^^ hash)
  let r := put r 12 (h + 1)
  let r := put r 10 mask
  put r 23#5 ((h+1) &&& mask)

def successor (l : Layout) (h : UInt32) := (h+1) &&& l.umask

private theorem load_header {l arena mem r h hash} (s : Live l arena mem r h hash) :
    header image mem r = some (loaded r l.unique_at (l.unique_at+h) (entry l arena h)) := by
  have bound := UInt32.not_le.mpr (s.view.bound h s.index)
  unfold header block
  rw [headerDecode]
  simp (disch := decide) [guard,headerOps,List.foldlM,step,operand,holds,read_put,load_put_other,
    s.view.start,s.slot,s.pending,NONE,bound,loaded]
  apply congrArg (put _ _)
  simpa using s.view.cell h s.index

private theorem reject_bucket {l arena mem r h hash} (s : Live l arena mem r h hash)
    (bucket : read r 26#5 = entry l arena h) (occupied : entry l arena h ≠ 0)
    (mismatch : l.umask < entry l arena h ^^^ hash) :
    reject image mem r = some (advanced r l.umask (entry l arena h) hash h) := by
  unfold reject block
  rw [rejectDecode]
  simp (disch := decide) [guard,rejectOps,List.foldlM,step,operand,holds,read_put,load_put_other,
    s.view.mask,s.slot,s.key,bucket,occupied,mismatch,advanced]


private theorem loaded_live {l arena mem r h hash} (s : Live l arena mem r h hash) (base i e : UInt32) :
    Live l arena mem (loaded r base i e) h hash := by
  refine ⟨s.view.frame ?_ ?_ ?_,s.index,?_,?_,?_⟩ <;> simp [loaded,raw_put,read_put,s.slot,s.key,s.pending]

private theorem advanced_live {l arena mem r h hash} (s : Live l arena mem r h hash) (e : UInt32) :
    Live l arena mem (advanced r l.umask e hash h) (successor l h) hash := by
  refine ⟨s.view.frame ?_ ?_ ?_,UInt32.and_le_right,?_,?_,?_⟩ <;>
    simp [advanced,successor,raw_put,read_put,s.key,s.pending]

def round (code : Array (BitVec 32)) (mem : Memory) (r : Registers) := do
  let first ← header code mem r
  reject code mem first

/-- A nonzero bucket whose fingerprint differs reaches the same loop header.
The next candidate and the extracted masked node index are the native values.
The live register/arena interface is preserved for further iterations. -/
theorem round_preserves {l arena mem r h hash} (s : Live l arena mem r h hash)
    (occupied : entry l arena h ≠ 0) (mismatch : l.umask < (entry l arena h ^^^ hash)) :
    ∃ out, round image mem r = some out ∧ Live l arena mem out (successor l h) hash ∧
      read out 27 = entry l arena h &&& l.umask := by
  let e := entry l arena h
  let first := loaded r l.unique_at (l.unique_at+h) e
  have reached : Live l arena mem first h hash := loaded_live s _ _ _
  have bucket : read first 26#5 = e := by simp [first,loaded,read_put]
  refine ⟨advanced first l.umask e hash h, ?_,advanced_live reached e,?_⟩
  · unfold round
    rw [load_header s]
    exact reject_bucket reached bucket occupied mismatch
  · simp [advanced,read_put,e]

/-- One step of the actual checked Oak loop, with exactly one unit of fuel.
The same nonzero test and unsigned fingerprint comparison pick the successor
without changing the original arena or its pending-edge sentinel. -/
theorem source_step (l : Layout) (arena : Array UInt32) (v flip low high hash h : UInt32)
    (fuel : Nat) (occupied : entry l arena h ≠ 0) (mismatch : l.umask < (entry l arena h ^^^ hash)) :
    Oak.CNFEmission.mk.loop1 l arena v flip low high hash h NONE (fuel+1) =
      Oak.CNFEmission.mk.loop1 l arena v flip low high hash (successor l h) NONE fuel := by
  have e : arena.getD (l.unique_at+h).toNat 0 = entry l arena h := rfl
  rw [Oak.CNFEmission.mk.loop1]
  simp only [e,beq_self_eq_true,if_true,beq_eq_false_iff_ne.mpr occupied,Bool.false_eq_true,
    if_false,UInt32.not_le.mpr mismatch,decide_false,Bool.false_and,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some,successor]

/-- Compose both guarded bucket loads with the real backward branch and Oak
continuation. No assumption about the contents of the successor is needed. -/
theorem next_bucket {l arena mem r h hash} (s : Live l arena mem r h hash)
    (occupied : entry l arena h ≠ 0) (mismatch : l.umask < (entry l arena h ^^^ hash))
    (v flip low high : UInt32) (fuel : Nat) :
    (do let next ← round image mem r
        let hit ← header image mem next
        pure (read hit 23, read hit 26)) = some (successor l h,entry l arena (successor l h)) ∧
    Oak.CNFEmission.mk.loop1 l arena v flip low high hash h NONE (fuel+1) =
        Oak.CNFEmission.mk.loop1 l arena v flip low high hash (successor l h) NONE fuel := by
  obtain ⟨out,run,reached,_⟩ := round_preserves s occupied mismatch
  refine ⟨?_,source_step _ _ _ _ _ _ _ _ _ occupied mismatch⟩
  rw [run]
  simp only [Option.bind_eq_bind,Option.bind_some,load_header reached,Option.pure_def,Option.some.injEq]
  simp [loaded,read_put,reached.slot]

/-- Positions of every memory read on this feasible itinerary, in order.
Only descriptor and bucket words are loaded. The three node arrays live on
the fallthrough of B.HI; the checked taken target bypasses that code. -/
def loadSites (code : Array (BitVec 32)) : Option (List Nat) := do
  let ops ← decoded code (headerPCs ++ rejectPCs ++ headerPCs)
  return ops.filterMap fun (pc,op) => match op with
    | .field _ _ _ | .indexed _ _ _ => some pc
    | _ => none

theorem rejected_load_sites : loadSites image = some [3,7,64,94,3,7] := by decide +kernel


-- The setup is the three words immediately preceding the loop image.
def enter (mem : Memory) (r : Registers) :=
  block ARM64Key.probeWords.toArray mem [0,1,2] 0 3 r

theorem shared_header : ARM64Key.probeWords.drop 3 = loopWords.take 8 := by decide +kernel

private def prepared (r : Registers) (mask hash : UInt32) :=
  put (put (put r 10 mask) 23 (hash &&& mask)) 25 NONE

private theorem enter_live {l arena mem r} (v : View l arena mem r) :
    ∃ out, enter mem r = some out ∧ Live l arena mem out ((read r 24#5) &&& l.umask) (read r 24#5) := by
  let ops : List (Nat × Op) := [(0,.field 10 19 20),(1,.mask 23 24 10),(2,.allOnes 25)]
  have check : decoded ARM64Key.probeWords.toArray [0,1,2] = some ops := by decide +kernel
  refine ⟨prepared r l.umask (read r 24#5),?_,v.frame ?_ ?_ ?_,UInt32.and_le_right,?_,?_,?_⟩
  · unfold enter block
    rw [check]
    simp [guard,ops,List.foldlM,step,operand,read_put,v.mask,prepared,NONE]
  all_goals simp [prepared,read_put,raw_put,NONE]

def keyHeader (mem : Memory) (s : ARM64Key.State) := do
  let out ← ARM64Key.execute ARM64Key.bytes s
  enter mem out.regs

private theorem home_live {l arena mem s} (v : View l arena mem s.regs) :
    ∃ out, keyHeader mem s = some out ∧
      Live l arena mem out (ARM64Key.key s &&& l.umask) (ARM64Key.key s) := by
  have eq := ARM64Key.normalized_key s
  cases run : ARM64Key.execute ARM64Key.bytes s with
  | none => rw [run] at eq; contradiction
  | some mid =>
    rw [run] at eq
    have raw := congrArg (fun t => t.2.2.2) (Option.some.inj eq)
    change mid.regs 24 = (ARM64Key.key s).toBitVec.zeroExtend 64 at raw
    have key : read mid.regs 24#5 = ARM64Key.key s := by
      change UInt32.ofBitVec ((mid.regs 24).extractLsb' 0 32) = ARM64Key.key s
      rw [raw,BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)]
      simp
    have unchanged (q : Reg) (h6 : q≠6#5) (h7 : q≠7#5) (h10 : q≠10#5) (h11 : q≠11#5)
        (h22 : q≠22#5) (h23 : q≠23#5) (h24 : q≠24#5) : mid.regs q = s.regs q := by
      have f := ARM64Key.frame s q h6 h7 h10 h11 h22 h23 h24
      rw [run] at f
      exact congrArg Prod.fst (Option.some.inj f)
    have keep19 : mid.regs 19#5 = s.regs 19#5 := by apply unchanged <;> decide
    have keep20 : mid.regs 20#5 = s.regs 20#5 := by apply unchanged <;> decide
    have keep21 : mid.regs 21#5 = s.regs 21#5 := by apply unchanged <;> decide
    have vv := v.frame keep19 keep20 (congrArg (fun x : BitVec 64 => UInt32.ofBitVec (x.extractLsb' 0 32)) keep21)
    obtain ⟨out,entered,live⟩ := enter_live vv
    exact ⟨out,by simpa only [keyHeader,run,Option.bind_eq_bind,Option.bind_some] using entered,key ▸ live⟩

/-- Entire path starting at the taken unequal-edge arm, across the first
collision and through the second load, together with the continuation of the
actual extracted Oak mk on those same inputs. -/
theorem home_collision (l : Layout) (arena : Array UInt32) (s : ARM64Key.State) (mem : Memory) (fuel : Nat)
    (different : read s.regs 4 ≠ read s.regs 5)
    (p : Physical l arena s mem) (g : Geometry l) (space : l.total.toNat ≤ arena.size)
    (occupied : entry l arena (ARM64Key.key s &&& l.umask) ≠ 0)
    (mismatch : l.umask < (entry l arena (ARM64Key.key s &&& l.umask) ^^^ ARM64Key.key s)) :
    let home := ARM64Key.key s &&& l.umask
    let next := successor l home
    (do let start ← keyHeader mem s
        let advanced ← round image mem start
        let hit ← header image mem advanced
        pure (read hit 23, read hit 26)) = some (next,entry l arena next) ∧
    Oak.CNFEmission.mk l arena (read s.regs 3) (read s.regs 4) (read s.regs 5) (fuel+1) =
      (Oak.CNFEmission.mk.loop1 l arena (read s.regs 3) (ARM64Key.flip s) (ARM64Key.low s)
        (ARM64Key.high s) (ARM64Key.key s) next NONE fuel).map (fun t => (t.2.2,t.1)) := by
  obtain ⟨out,run,live⟩ := home_live (View.physical p g space)
  obtain ⟨native,source⟩ := next_bucket live occupied mismatch (read s.regs 3)
    (ARM64Key.flip s) (ARM64Key.low s) (ARM64Key.high s) fuel
  refine ⟨by rw [run]; exact native,?_⟩
  rw [Oak.CNFEmission.mk]
  simp only [beq_eq_false_iff_ne.mpr different,Bool.false_eq_true,if_false]
  let cont n h := Oak.CNFEmission.mk.loop1 l arena (read s.regs 3) (ARM64Key.flip s)
    (ARM64Key.low s) (ARM64Key.high s) (ARM64Key.key s) h NONE n
  let home := ARM64Key.key s &&& l.umask
  change ((cont (fuel+1) home).bind (fun t => some (t.2.2,t.1))).bind (fun t => some (t.1,t.2)) =
    (cont fuel (successor l home)).map _
  change cont (fuel+1) home = cont fuel (successor l home) at source
  rw [source]
  cases cont fuel (successor l home) <;> rfl

end Oak.BDDUnique.ARM64Probe
