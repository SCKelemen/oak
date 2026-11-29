import Oak.AArch64BitwiseFunction
import Oak.AArch64SpillMemory

/-!
# Nested calls with two packed stack arguments on Darwin ARM64

This executable projection reads the entire text of two adjacent compiled functions.
Its decoder accepts the instruction forms those bodies need. Word-register arithmetic
wraps at 32 bits, BL writes the real address of its continuation, RET reads a register,
and stack stores and loads share an arbitrary little-endian byte memory.

The two function extents come from a linked Mach-O fixture. Text may start at any
origin; the program counter is stored relative to it. The memory projection assumes
ordinary, mapped, writable stack memory and excludes faults and asynchronous events.
-/

set_option autoImplicit false
namespace Oak.AArch64NestedCall

open Oak.AArch64BitwiseFunction (Registers readX readW writeW takeWord decodeRet)
open Oak.AArch64SpillMemory (Memory loadBytes storeBytes writeReg)

abbrev Reg := BitVec 5
inductive Instruction where
  | spAdjust (subtract : Bool) (amount : Nat)
  | addImm (dst src : Reg) (amount : BitVec 32)
  | addRegs (dst left right : Reg)
  | mov (dst src : Reg)
  | stack (load wide : Bool) (reg : Reg) (offset : Nat)
  | pair (load : Bool) (first second : Reg) (offset : Nat)
  | call (offset : BitVec 64)
  | ret (src : Reg)
  deriving DecidableEq, Repr

/-- Only unshifted arithmetic, plain register moves, nonnegative fixed-offset
SP-relative W/X accesses and X pairs, direct BL and ordinary RET are admitted. -/
def decode (word : BitVec 32) : Option Instruction := do
  let rd := word.extractLsb' 0 5
  let rn := word.extractLsb' 5 5
  let rm := word.extractLsb' 16 5
  let imm := word.extractLsb' 10 12
  let fixed := word &&& 0xffc003ff#32
  if fixed == 0xd10003ff#32 || fixed == 0x910003ff#32 then
    return .spAdjust (fixed == 0xd10003ff#32) imm.toNat
  if word &&& 0xffc00000#32 == 0x11000000#32 && rn != 31#5 && rd != 31#5 then
    return .addImm rd rn (imm.zeroExtend 32)
  if word &&& 0xffe0fc00#32 == 0x0b000000#32 then return .addRegs rd rn rm
  if word &&& 0xffe0ffe0#32 == 0x2a0003e0#32 then return .mov rd rm
  if let some a := Oak.AArch64SpillMemory.decode word then
    match a.kind with
    | .w32 => return .stack a.load false a.rt a.offset
    | .x64 => return .stack a.load true a.rt a.offset
    | _ => return ← none
  -- Fix SP, the signed offset's sign bit (nonnegative only), and no writeback.
  let pairTag := word &&& 0xffe003e0#32
  if pairTag == 0xa90003e0#32 || pairTag == 0xa94003e0#32 then
    let second := word.extractLsb' 10 5
    if pairTag == 0xa94003e0#32 && rd == second then return ← none
    return .pair (pairTag == 0xa94003e0#32) rd second ((word.extractLsb' 15 7).toNat * 8)
  if word &&& 0xfc000000#32 == 0x94000000#32 then
    return .call ((word.extractLsb' 0 26 ++ 0#2).signExtend 64)
  return .ret (← decodeRet word)

/-- Decode every complete little-endian word and reject a partial final instruction. -/
def decodeText : List UInt8 → Option (List Instruction)
  | [] => some []
  | a :: b :: c :: d :: tail => do
      let (word, _) ← takeWord [a,b,c,d]
      return (← decode word) :: (← decodeText tail)
  | _ => none

structure State where
  regs : Registers
  sp : Nat
  mem : Memory
  pc : BitVec 64

def advance (s : State) := {s with pc := s.pc + 4}

/-- The guards keep the natural-address stack projection within the 64-bit
address space. All memory instructions in the fixture have a 16-byte-aligned SP. -/
def validAccess (sp offset size : Nat) : Bool :=
  decide (sp % 16 = 0 ∧ sp + offset + size ≤ 2^64)

def execute (origin : BitVec 64) (d : Instruction) (s : State) : Option State :=
  let t := advance s
  match d with
  | .spAdjust true n =>
    if n ≤ s.sp then some {t with sp := s.sp - n} else none
  | .spAdjust false n =>
    if s.sp + n < 2^64 then some {t with sp := s.sp + n} else none
  | .addImm dst src imm => some {t with regs := writeW s.regs dst (readW s.regs src + imm)}
  | .addRegs dst a b => some {t with regs := writeW s.regs dst (readW s.regs a + readW s.regs b)}
  | .mov dst src => some {t with regs := writeW s.regs dst (readW s.regs src)}
  | .stack load wide r offset =>
    let size := if wide then 8 else 4
    let addr := s.sp + offset
    if !validAccess s.sp offset size then none
    else if load then
      let value := loadBytes size s.mem addr
      some {t with regs := if wide then writeReg s.regs r value else writeW s.regs r (value.truncate 32)}
    else some {t with mem := storeBytes size s.mem addr (readX s.regs r)}
  | .pair load a b offset =>
    let addr := s.sp + offset
    if !validAccess s.sp offset 16 then none
    else if load then
      some {t with regs := writeReg (writeReg s.regs a (loadBytes 8 s.mem addr)) b (loadBytes 8 s.mem (addr+8))}
    else some {t with mem := storeBytes 8 (storeBytes 8 s.mem addr (readX s.regs a)) (addr+8) (readX s.regs b)}
  | .call offset => some {s with pc := s.pc + offset, regs := writeReg s.regs 30 (origin + (s.pc + 4))}
  | .ret r => some {s with pc := readX s.regs r - origin}

/-- PC is represented by its byte displacement from the text origin. BL
stores the architectural continuation; RET converts its architectural target
back to a displacement. A large or unaligned displacement cannot fetch. -/
def fetch (code : List Instruction) (pc : BitVec 64) : Option Instruction :=
  if pc.toNat % 4 != 0 then none else code[pc.toNat / 4]?

/-- Run exactly the supplied instruction count with an actual resolved PC at every fetch. -/
def run : Nat → BitVec 64 → List Instruction → State → Option State
  | 0, _, _, s => some s
  | n+1, origin, code, s => do
    let d ← fetch code s.pc
    let t ← execute origin d s
    run n origin code t

def mix : List Instruction := [.spAdjust true 80, .stack true false 9 80, .stack true false 10 84,
  .addRegs 0 9 10, .spAdjust false 80, .ret 30]
def outer : List Instruction := [
  .spAdjust true 128, .pair false 29 30 16, .stack false true 20 40,
  .addImm 1 0 3, .addImm 0 0 20, .mov 9 31, .mov 20 1,
  .stack false false 0 0, .mov 2 31, .mov 3 31, .mov 4 31, .mov 5 31, .mov 6 31, .mov 7 31,
  .mov 1 31, .mov 0 31, .stack false false 9 4, .call (-92),
  .stack false false 0 4, .mov 0 31, .mov 1 31, .mov 2 31, .mov 3 31, .mov 4 31,
  .mov 5 31, .mov 6 31, .mov 7 31, .stack false false 20 0, .call (-136),
  .stack true true 20 40, .pair true 29 30 16, .spAdjust false 128, .ret 30]

def fixture := mix ++ outer

structure Observation where
  result : BitVec 64
  calleeSaved : BitVec 64
  outsideFrame : BitVec 8
  saved30 : BitVec 64
  sp : Nat
  pc : BitVec 64
  deriving DecidableEq

def observe (origin : BitVec 64) (r : Reg) (a : Nat) (s : State) : Observation :=
  ⟨s.regs 0, s.regs r, s.mem a, s.regs 30, s.sp, origin + s.pc⟩

private theorem load_word (m : Memory) (a : Nat) (v : BitVec 64) :
    (loadBytes 4 (storeBytes 4 m a v) a).truncate 32 = v.truncate 32 := by
  have h := Oak.AArch64SpillMemory.load_store .w32 m a v
  simpa [Oak.AArch64SpillMemory.normalize, Oak.AArch64SpillMemory.Kind.bytes] using
    congrArg (fun w : BitVec 64 => w.truncate 32) h

private theorem load_x (m : Memory) (a : Nat) (v : BitVec 64) :
    loadBytes 8 (storeBytes 8 m a v) a = v :=
  Oak.AArch64SpillMemory.load_store .x64 m a v

private theorem writeW_apply (rs : Registers) (dst : Reg) (v : BitVec 32) (r : Reg) :
    writeW rs dst v r = if dst != 31#5 && r == dst then v.zeroExtend 64 else rs r := rfl
private theorem writeX_apply (rs : Registers) (dst : Reg) (v : BitVec 64) (r : Reg) :
    writeReg rs dst v r = if dst != 31#5 && r == dst then v else rs r := rfl

private theorem relative_link (origin off : BitVec 64) : origin + off - origin = off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
private theorem absolute_return (origin addr : BitVec 64) : origin + (addr - origin) = addr := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

private theorem low32 (x : BitVec 32) :
    (x.zeroExtend 64).extractLsb' 0 32 = x := by
  ext i hi
  simp [BitVec.getElem_extractLsb', hi, show i < 64 by omega]

private theorem calleeSavedCases : ∀ r : Reg, 19 ≤ r.toNat → r.toNat ≤ 29 →
    r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem linearStep {n : Nat} {origin : BitVec 64} {r : Reg} {a : Nat} {code : List Instruction} {s t : State}
    {op : Instruction} {expected : Observation}
    (hf : fetch code s.pc = some op) (hs : execute origin op s = some t)
    (tail : (run n origin code t).map (observe origin r a) = some expected) :
    (run (n+1) origin code s).map (observe origin r a) = some expected := by
  simpa only [run, hf, Bind.bind, Option.bind, hs] using tail

/-- The nested call's first stack argument is live across the evaluation of
its second argument. Both calls execute their decoded callee and return to
their own link value. The incoming register file and memory are unrestricted. -/
theorem nested_return (origin : BitVec 64) (regs : Registers) (mem : Memory)
    (block : Nat) (fits : 16*block+208 < 2^64)
    (r : Reg) (hr : 19 ≤ r.toNat ∧ r.toNat ≤ 29)
    (a : Nat) (ha : a < 16*block ∨ 16*block+208 ≤ a) :
    (run 45 origin fixture ⟨regs, 16*block+208, mem, 24⟩).map (observe origin r a) =
      some ⟨((readW regs 0 + 3) + (readW regs 0 + 20)).zeroExtend 64,
        regs r, mem a, regs 30, 16*block+208, regs 30⟩ := by
  have range : 16 * block + 208 < 18446744073709551616 := fits
  iterate 45
    apply linearStep
    case hf =>
      conv =>
        lhs
        simp [fetch, fixture, mix, outer]
    case hs =>
      conv =>
        lhs
        simp (disch := omega) [execute, advance, validAccess, writeW_apply, writeX_apply, Nat.add_assoc, Nat.add_sub_assoc,
          readW, readX, load_x, load_word, Oak.AArch64SpillMemory.load_disjoint, low32, relative_link]
      all_goals split <;> first | omega | rfl
  have choices := calleeSavedCases r hr.1 hr.2
  simp only [run, Option.map_some, observe, Option.some.injEq, Observation.mk.injEq]
  repeat' apply And.intro
  all_goals first
    | rfl
    | exact absolute_return _ _
    | solve | simp (disch := omega) only [Oak.AArch64SpillMemory.store_outside]
    | solve | simp [writeW_apply, writeX_apply]
    | rcases choices with h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl

/-- A linked instruction range is aligned and representable without wrapping. -/
def validTextAddress (origin : BitVec 64) (size : Nat) : Bool :=
  decide (origin.toNat % 4 = 0 ∧ origin.toNat + size ≤ 2^64)

/-- Projected instruction fetch assumes executable immutable text disjoint from
the writable stack. The last return observes the caller-provided target. -/
def invoke (text : List UInt8) (origin : BitVec 64) (regs : Registers)
    (sp : Nat) (mem : Memory) (r : Reg) (a : Nat) : Option Observation :=
  if validTextAddress origin text.length then
    (decodeText text).bind fun code => (run 45 origin code ⟨regs, sp, mem, 24⟩).map (observe origin r a)
  else none

/-- 208 bytes cover the caller's 128-byte frame and each 80-byte callee frame.
For every entry state the integer callee-saved registers, link, stack
pointer, and every byte outside those frames are preserved. -/
def CorrectAt (text : List UInt8) (origin : BitVec 64) : Prop :=
  ∀ (regs : Registers) (mem : Memory) (block : Nat), 16*block+208 < 2^64 →
    ∀ (r : Reg), 19 ≤ r.toNat ∧ r.toNat ≤ 29 →
    ∀ (a : Nat), a < 16*block ∨ 16*block+208 ≤ a →
    invoke text origin regs (16*block+208) mem r a = some
      ⟨(2 * readW regs 0 + 23).zeroExtend 64, regs r, mem a, regs 30, 16*block+208, regs 30⟩

private theorem oak_result (x : BitVec 32) : (x+3) + (x+20) = 2*x+23 := by
  change (x + 3#32) + (x + 20#32) = 2#32*x + 23#32
  rw [BitVec.two_mul, show 23#32 = 3#32 + 20#32 by decide]
  ac_rfl

theorem correctAt (text : List UInt8) (origin : BitVec 64) (h : decodeText text = some fixture)
    (valid : validTextAddress origin text.length = true) :
    CorrectAt text origin := by
  intro regs mem block fits r hr a ha
  simp only [invoke, valid, if_true, h, Option.bind_some]
  rw [← oak_result]
  exact nested_return origin regs mem block fits r hr a ha

end Oak.AArch64NestedCall
