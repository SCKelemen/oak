import Oak.BDDUniqueState
import Oak.LRATHeaderMemory
import Oak.BDDUniqueARM64Words
import Oak.AArch64BitwiseFunction
import Oak.LRATRV64Bytes

/-! The selected AArch64 `mk` takes the unequal-cofactor branch with the
variable and original edges in W3/W4/W5. Its next 21 instructions normalize
the cofactors and compute the extracted Oak hash using only registers. The
following 11 instructions mask the hash, test the span length and read the
first bucket. The object correspondence test pins both regions and checks
that the out-of-range branch targets BRK #1. The memory model assumes ordinary
no-fault little-endian loads. Instruction fetch, faults and subsequent probes
are outside this local result. -/
set_option autoImplicit false
namespace Oak.BDDUnique.ARM64Key
open Oak.AArch64BitwiseFunction (Registers readW writeW)

abbrev Reg := BitVec 5

inductive Op where
  | lowBit (d a : Reg)
  | xor (d a b : Reg)
  | movZ (d : Reg) (literal : UInt32)
  | movK16 (d : Reg) (literal : UInt32)
  | mul (d a b : Reg)
  | lsr (d a : Reg) (shift : UInt32)
  deriving DecidableEq, Repr

/-- Fixed width, shift fields, and register alias operands are checked: MUL is
MADD with WZR as its accumulator, and LSR is UBFM with imms=31. -/
def decode (w : BitVec 32) : Option Op :=
  let d := w.extractLsb' 0 5
  let a := w.extractLsb' 5 5
  let b := w.extractLsb' 16 5
  let imm := UInt32.ofNat (w.extractLsb' 5 16).toNat
  if w &&& 0xfffffc00 = 0x12000000 then some (.lowBit d a)
  else if w &&& 0xffe0fc00 = 0x4a000000 then some (.xor d a b)
  else if w &&& 0xffe00000 = 0x52800000 then some (.movZ d imm)
  else if w &&& 0xffe00000 = 0x72a00000 then some (.movK16 d imm)
  else if w &&& 0xffe0fc00 = 0x1b007c00 then some (.mul d a b)
  else if w &&& 0xffe0fc00 = 0x53007c00 then some (.lsr d a (UInt32.ofNat b.toNat))
  else none

def read (r : Registers) (i : Reg) := UInt32.ofBitVec (readW r i)
def put (r : Registers) (i : Reg) (v : UInt32) := writeW r i v.toBitVec

def applyOp (r : Registers) : Op → Registers
  | .lowBit d a => put r d (read r a &&& 1)
  | .xor d a b => put r d (read r a ^^^ read r b)
  | .movZ d imm => put r d imm
  | .movK16 d imm => put r d ((read r d &&& (0xffff : UInt32)) ||| (imm <<< (16 : UInt32)))
  | .mul d a b => put r d (read r a * read r b)
  | .lsr d a shift => put r d (read r a >>> shift)

abbrev State := Oak.AArch64BitwiseFunction.State

def execute (bytes : List (BitVec 8)) (s : State) : Option State := do
  let words ← Oak.LRATRV64Bytes.decodeWords bytes
  let ops ← words.mapM decode
  return { s with regs := ops.foldl applyOp s.regs, pc := s.pc + BitVec.ofNat 64 bytes.length }

def bytes := words.flatMap Oak.RiscVBranchEncoding.wordBytes

private def program : List Op :=
  [.lowBit 6 5, .xor 7 4 6, .xor 22 5 6,
   .movZ 10 0x79b1, .movK16 10 0x9e37, .mul 23 3 10,
   .movZ 11 0xca77, .movK16 11 0x85eb, .mul 10 7 11, .xor 23 23 10,
   .movZ 11 0xae3d, .movK16 11 0xc2b2, .mul 10 22 11, .xor 23 23 10,
   .lsr 11 23 15, .xor 23 23 11, .movZ 10 0xeb2f, .movK16 10 0x27d4,
   .mul 23 23 10, .lsr 11 23 13, .xor 24 23 11]

private theorem run (s : State) :
    execute bytes s = some {s with regs:=program.foldl applyOp s.regs, pc:=s.pc+84} := by
  have assembled : Oak.LRATRV64Bytes.decodeWords bytes=some words := by decide +kernel
  have exactOps : words.mapM decode=some program := by decide +kernel
  have length : BitVec.ofNat 64 bytes.length = 84 := by decide +kernel
  unfold execute
  rw [assembled]
  simp only [Option.bind_eq_bind,Option.bind_some,exactOps,Option.pure_def,length]

private theorem read_put (r : Registers) (q d : Reg) (v : UInt32) :
    read (put r d v) q = if q=31#5 then 0 else if q=d then v else read r q := by
  by_cases z : q=31#5
  · simp [read,readW,z]
  by_cases same : q=d
  · subst d; simp [read,put,readW,writeW,z,BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)]
  · simp [read,put,readW,writeW,z,same]

private theorem raw_put (r : Registers) (q d : Reg) (v : UInt32) :
    put r d v q = if d≠31#5 ∧ q=d then v.toBitVec.zeroExtend 64 else r q := by
  simp [put,writeW]

def flip (s : State) := read s.regs 5 &&& 1
def low (s : State) := read s.regs 4 ^^^ flip s
def high (s : State) := read s.regs 5 ^^^ flip s
def key (s : State) := hashWord (read s.regs 3) (low s) (high s)

theorem normalized_key (s : State) :
    (execute bytes s).map (fun out => (read out.regs 6,read out.regs 7,read out.regs 22,out.regs 24)) =
      some (flip s,low s,high s,(key s).toBitVec.zeroExtend 64) := by
  rw [run]
  simp [program,List.foldl,applyOp,raw_put,read_put,flip,low,high,key,hashWord,Oak.CNFEmission.hash3]

/-- Feed the registers produced by these bytes to the extracted Oak probe
loop. For every fuel and memory the resulting edge and arena (or exhaustion)
agree with running the extracted mk from its original unequal inputs. -/
theorem source_continuation (l : Oak.CNFEmission.Layout) (arena : Array UInt32) (s : State) (fuel : Nat)
    (different : read s.regs 4 ≠ read s.regs 5) :
    (do
      let (f,lo,hi,x24) ← (execute bytes s).map (fun out =>
        (read out.regs 6,read out.regs 7,read out.regs 22,out.regs 24))
      let h := UInt32.ofBitVec (x24.extractLsb' 0 32)
      let (out,_,found) ← Oak.CNFEmission.mk.loop1 l arena (read s.regs 3) f lo hi h
        (h &&& l.umask) Oak.CNFEmission.NONE fuel
      pure (found,out)) =
      Oak.CNFEmission.mk l arena (read s.regs 3) (read s.regs 4) (read s.regs 5) fuel := by
  rw [normalized_key,Oak.CNFEmission.mk]
  simp only [Option.bind_eq_bind,Option.bind_some,beq_eq_false_iff_ne.mpr different,
    Bool.false_eq_true,if_false,BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)]
  have keep (x : Option (UInt32 × Array UInt32)) : x.bind (fun t => some (t.1,t.2)) = x := by
    cases x <;> rfl
  simp [Oak.CNFEmission.hash3,hashWord,key,low,high,flip,keep]

theorem frame (s : State) (q : Reg) (h6 : q≠6#5) (h7 : q≠7#5) (h10 : q≠10#5) (h11 : q≠11#5)
    (h22 : q≠22#5) (h23 : q≠23#5) (h24 : q≠24#5) :
    (execute bytes s).map (fun out => (out.regs q,out.sp,out.nzcv,out.pc)) =
      some (s.regs q,s.sp,s.nzcv,s.pc+84) := by
  rw [run]
  simp [program,List.foldl,applyOp,raw_put,h6,h7,h10,h11,h22,h23,h24]


/-! First-probe register and control-flow projection. CMP plus its immediately
following conditional branch is decoded as a pair. A taken branch leaves this
fallthrough path. The byte memory supplies no-fault little-endian word loads. -/
open Oak.AArch64SpillMemory (Memory)
open Oak.LRATHeaderMemory (read32 Represents)
open Oak.CNFEmission (Layout)

private inductive ProbeOp where
  | field (d base : Reg) (byteOffset : Nat)
  | indexed (d base index : Reg)
  | mask (d a b : Reg)
  | allOnes (d : Reg)
  | add (d a b : Reg)
  | requireEqual (a b : Reg)
  | requireBelow (a b : Reg)
  deriving DecidableEq

private def decodeProbe : List (BitVec 32) → Option (List ProbeOp)
  | [] => some []
  | w :: rest => do
    let d := w.extractLsb' 0 5
    let a := w.extractLsb' 5 5
    let b := w.extractLsb' 16 5
    if w &&& 0xffe0fc1f = 0x6b00001f then
      let br :: after := rest | none
      let cond := br &&& 0xff00001f
      let guard ← if cond = 0x54000001 then some (.requireEqual a b)
        else if cond = 0x54000002 then some (.requireBelow a b) else none
      return guard :: (← decodeProbe after)
    else
      let op ← if w &&& 0xffc00000 = 0xb9400000 ∧ a ≠ 31 then
          some (.field d a ((w.extractLsb' 10 12).toNat * 4))
        else if w &&& 0xffe0fc00 = 0xb8605800 ∧ a ≠ 31 then some (.indexed d a b)
        else if w &&& 0xffe0fc00 = 0x0a000000 then some (.mask d a b)
        else if w &&& 0xffffffe0 = 0x12800000 then some (.allOnes d)
        else if w &&& 0xffe0fc00 = 0x0b000000 then some (.add d a b)
        else none
      return op :: (← decodeProbe rest)

def loadWord (mem : Memory) (r : Registers) (base : Reg) (off : Nat) :=
  UInt32.ofBitVec (read32 mem (((r base).toNat + off) % 2^64))

private theorem load_at (mem : Memory) (r : Registers) (base : Reg) (off : Nat) (v : UInt32)
    (fit : (r base).toNat+off < 2^64) (cell : read32 mem ((r base).toNat+off) = v.toBitVec) :
    loadWord mem r base off = v :=
  congrArg UInt32.ofBitVec ((congrArg (read32 mem) (Nat.mod_eq_of_lt fit)).trans cell)

private def probeOp (mem : Memory) (r : Registers) : ProbeOp → Option Registers
  | .field d base off => some (put r d (loadWord mem r base off))
  | .indexed d base i => some (put r d (loadWord mem r base ((read r i).toNat*4)))
  | .mask d a b => some (put r d (read r a &&& read r b))
  | .allOnes d => some (put r d 0xffffffff)
  | .add d a b => some (put r d (read r a + read r b))
  | .requireEqual a b => if read r a = read r b then some r else none
  | .requireBelow a b => if read r a < read r b then some r else none

def probeBytes := probeWords.flatMap Oak.RiscVBranchEncoding.wordBytes

def probe (code : List (BitVec 8)) (mem : Memory) (r : Registers) : Option UInt32 := do
  let ws ← Oak.LRATRV64Bytes.decodeWords code
  let ops ← decodeProbe ws
  let out ← ops.foldlM (probeOp mem) r
  return read out 26

private def first : List ProbeOp :=
  [.field 10 19 20, .mask 23 24 10, .allOnes 25, .allOnes 11, .requireEqual 25 11,
   .field 11 19 16, .add 11 11 23, .requireBelow 11 21, .indexed 26 20 11]

/-- Raw span check: even for non-representative inputs, a short span exits the
projected fallthrough before the indexed load. The source addition is u32. -/
theorem probe_result (mem : Memory) (r : Registers) :
    let i := loadWord mem r 19 16 + (read r 24 &&& loadWord mem r 19 20)
    probe probeBytes mem r = if i < read r 21 then some (loadWord mem r 20 (i.toNat*4)) else none := by
  have ws : Oak.LRATRV64Bytes.decodeWords probeBytes = some probeWords := by decide +kernel
  have ops : decodeProbe probeWords = some first := by decide +kernel
  unfold probe
  rw [ws]
  simp only [Option.bind_eq_bind,Option.bind_some,ops,first]
  by_cases h : loadWord mem r 19 16 + (read r 24 &&& loadWord mem r 19 20) < read r 21
  · simp [loadWord] at h
    simp [List.foldlM,probeOp,read_put,raw_put,loadWord,h]
  · simp [loadWord] at h
    have leave := UInt32.not_lt.mpr h
    simp [List.foldlM,probeOp,read_put,raw_put,loadWord,leave]

/-- The mask and offset are the two Layout words actually loaded in this
slice. The span length is in words. The byte range assumptions exclude wrapped
addresses, and Represents identifies each four-byte load with its Oak cell. -/
structure Physical (l : Layout) (arena : Array UInt32) (s : State) (mem : Memory) : Prop where
  mask : read32 mem ((s.regs 19).toNat+20) = l.umask.toBitVec
  start : read32 mem ((s.regs 19).toNat+16) = l.unique_at.toBitVec
  layoutFits : (s.regs 19).toNat+24 ≤ 2^64
  represented : Represents mem (s.regs 20).toNat arena
  spanFits : (s.regs 20).toNat+arena.size*4 ≤ 2^64
  length : (read s.regs 21).toNat = arena.size

def keyProbe (mem : Memory) (s : State) := do
  let mid ← execute bytes s
  probe probeBytes mem mid.regs

/-- On the unequal-edge arm the emitted prefix executes the source normalization
and hash, passes the unsigned span check and loads the first packed bucket.
Geometry is discharged by the production allocator theorem `BDDUnique.geometry`. -/
theorem first_bucket (l : Layout) (arena : Array UInt32) (s : State) (mem : Memory)
    (physical : Physical l arena s mem) (geo : Geometry l) (space : l.total.toNat ≤ arena.size) :
    keyProbe mem s = some (entry l arena (key s &&& l.umask)) := by
  let i := l.unique_at + (key s &&& l.umask)
  have valid : i.toNat < arena.size :=
    Nat.lt_of_lt_of_le (geo.cells (.slot _) (UInt32.and_le_right (a:=key s) (b:=l.umask))) space
  have bound : i < read s.regs 21 := UInt32.lt_iff_toNat_lt.mpr (physical.length ▸ valid)
  have table := physical.represented i.toNat valid
  have maskAt : loadWord mem s.regs 19 20 = l.umask :=
    load_at _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 20<24) _) physical.layoutFits) physical.mask
  have firstAt : loadWord mem s.regs 19 16 = l.unique_at :=
    load_at _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 16<24) _) physical.layoutFits) physical.start
  have scaled := Nat.mul_lt_mul_of_pos_right valid (by decide : 0<4)
  have cellAt : loadWord mem s.regs 20 (i.toNat*4) = entry l arena (key s &&& l.umask) :=
    load_at mem s.regs 20 (i.toNat*4) (arena.getD i.toNat 0)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left scaled _) physical.spanFits) table
  obtain ⟨mid, ran⟩ : ∃ mid, execute bytes s = some mid := ⟨_,run s⟩
  let r := mid.regs
  have closed (q : Reg) (h6 : q≠6#5) (h7 : q≠7#5) (h10 : q≠10#5) (h11 : q≠11#5)
      (h22 : q≠22#5) (h23 : q≠23#5) (h24 : q≠24#5) : r q = s.regs q := by
    have eq := frame s q h6 h7 h10 h11 h22 h23 h24
    rw [ran] at eq
    exact (Option.some.inj eq |> congrArg Prod.fst)
  have h19 := closed 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 := closed 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 := closed 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have computed : read r 24 = key s := by
    have eq := normalized_key s
    rw [ran] at eq
    have raw := congrArg (fun t => t.2.2.2) (Option.some.inj eq)
    change mid.regs 24 = (key s).toBitVec.zeroExtend 64 at raw
    change UInt32.ofBitVec ((mid.regs 24).extractLsb' 0 32) = key s
    rw [raw,BitVec.extractLsb'_setWidth_of_le (by decide : 0+32≤64)]
    simp
  have m : loadWord mem r 19 20 = l.umask := by simpa only [loadWord,h19] using maskAt
  have u : loadWord mem r 19 16 = l.unique_at := by simpa only [loadWord,h19] using firstAt
  have c : loadWord mem r 20 (i.toNat*4) = entry l arena (key s &&& l.umask) := by simpa only [loadWord,h20] using cellAt
  have len : read r 21 = read s.regs 21 :=
    congrArg (fun x : BitVec 64 => UInt32.ofBitVec (x.extractLsb' 0 32)) h21
  unfold keyProbe
  rw [ran]
  simp only [Option.bind_eq_bind,Option.bind_some,probe_result]
  change (if loadWord mem r 19 16 + (read r 24 &&& loadWord mem r 19 20) < read r 21 then _ else _) = _
  rw [m,u,computed,len]
  exact (if_pos bound).trans (congrArg some c)

end Oak.BDDUnique.ARM64Key
