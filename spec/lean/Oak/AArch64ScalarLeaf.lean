import Oak.ScalarElaboration
import Oak.NativeBitwiseObject

/-! A closed source-to-object slice for two-register arithmetic and logical
leaves. The source is a canonical declaration, and admission examines the
complete relocatable ELF. The execution model covers successful scalar
register execution and ordinary RET under the flat section loader. -/

set_option autoImplicit false
namespace Oak.AArch64ScalarLeaf

open Oak.ScalarElaboration (Op Surface Eval Context)
open Oak.AArch64BitwiseFunction (State readX takeWord decodeRet)
open Oak.NativeBitwiseObject (fromUInt8 toUInt8)

inductive Size | w32 | x64 deriving DecidableEq, Repr

def Size.width : Size → Oak.ScalarElaboration.Width
  | .w32 => .u32 | .x64 => .u64

def source (size : Size) (op : Op) : String :=
  let ty := match size with | .w32 => "u32" | .x64 => "u64"
  let symbol := match op with
    | .add => "+" | .sub => "-" | .mul => "*" | .and => "&" | .or => "|" | .xor => "^"
  "pub combine: (a: " ++ ty ++ ", b: " ++ ty ++ "): " ++ ty ++ " = (a " ++ symbol ++ " b)\n"

def context (size : Size) : Context :=
  Oak.ScalarElaboration.context [("a", size.width), ("b", size.width)]

def expression (op : Op) : Surface := .bin op (.var "a") (.var "b")

def asmOp : Op → Oak.AssemblerSemantics.Op
  | .add => .add | .sub => .sub | .mul => .mul
  | .and => .and | .or => .orr | .xor => .eor

structure Instruction where
  size : Size
  op : Op
  rd : BitVec 5
  rn : BitVec 5
  rm : BitVec 5

/-- Fix every non-register field. ADD/SUB and logical operations take an
unshifted, non-inverted operand. MUL is MADD with a zero accumulator. -/
def decode (word : BitVec 32) : Option Instruction := do
  let op ← match (word &&& 0x7fe0fc00#32).toNat with
    | 0x0b000000 => some Op.add | 0x4b000000 => some .sub | 0x1b007c00 => some .mul
    | 0x0a000000 => some .and | 0x2a000000 => some .or | 0x4a000000 => some .xor
    | _ => none
  let size := if word.getLsbD 31 then Size.x64 else .w32
  return ⟨size, op, word.extractLsb' 0 5, word.extractLsb' 5 5, word.extractLsb' 16 5⟩

def result (size : Size) (op : Op) (a b : BitVec 64) : BitVec 64 :=
  match size with
  | .w32 => (Oak.AssemblerSemantics.apply (asmOp op) (a.truncate 32) (b.truncate 32)).zeroExtend 64
  | .x64 => Oak.AssemblerSemantics.apply (asmOp op) a b

def execute (d : Instruction) (s : State) : State :=
  let v := result d.size d.op (readX s.regs d.rn) (readX s.regs d.rm)
  { s with pc := s.pc + 4, regs := fun r => if r == d.rd && r != 31#5 then v else s.regs r }

def invoke (bytes : List UInt8) (s : State) : Option State := do
  let (word, more) ← takeWord bytes
  let instruction ← decode word
  let next := execute instruction s
  let (ret, trailing) ← takeWord more
  let rn ← decodeRet ret
  if trailing.isEmpty then some { next with pc := readX next.regs rn } else none

def body (size : Size) (op : Op) : List UInt8 :=
  let hi : UInt8 := match op with
    | .add => 0x0b | .sub => 0x4b | .mul => 0x1b
    | .and => 0x0a | .or => 0x2a | .xor => 0x4a
  [0, (if op == .mul then 0x7c else 0), 1,
    (if size == .x64 then hi ||| 0x80 else hi), 0xc0, 3, 0x5f, 0xd6]

def returned (size : Size) (op : Op) (s : State) : State :=
  { s with pc := s.regs 30#5, regs := fun r =>
      if r == 0#5 then result size op (s.regs 0#5) (s.regs 1#5) else s.regs r }

theorem decoded_execution (size : Size) (op : Op) (s : State) :
    invoke (body size op) s = some (returned size op s) := by
  cases size <;> cases op <;> simp [body, invoke, decode, takeWord, decodeRet,
    execute, returned, readX] <;>
    funext r <;> by_cases h : r = 0#5 <;> simp [h]

def inputs (s : State) : Oak.LoweringRefinement.Env :=
  fun n => if n = "a" then (s.regs 0#5).toNat else (s.regs 1#5).toNat

theorem result_semantics (size : Size) (op : Op) (s : State) :
    Eval (context size) (inputs s) (expression op) size.width
      (((returned size op s).regs 0#5).toNat) := by
  have ha := Eval.var (Γ := context size) (ρ := inputs s) "a" size.width (by simp [context, Oak.ScalarElaboration.context])
  have hb := Eval.var (Γ := context size) (ρ := inputs s) "b" size.width (by simp [context, Oak.ScalarElaboration.context])
  have rule := Eval.bin op ha hb (by simp)
  have narrow (n : Nat) : n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have wide (v : BitVec 64) : v.toNat % 18446744073709551616 = v.toNat := Nat.mod_eq_of_lt v.isLt
  cases size <;> cases op <;> simpa [returned, result, inputs, asmOp,
    Oak.AssemblerSemantics.apply, Size.width, Oak.ScalarElaboration.Width.ty,
    Oak.ScalarElaboration.Width.widest, Oak.ScalarElaboration.Op.natural, expression,
    Oak.LoweringRefinement.Ty.width, BitVec.truncate, narrow, wide] using rule

def accepts (src : String) (obj : Oak.MinimalELF.Bytes) (size : Size) (op : Op) : Bool :=
  src == source size op &&
    Oak.NativeBitwiseObject.accepts .arm64 (fromUInt8 "combine".toUTF8.data.toList)
      obj (fromUInt8 (body size op))

/-- Source text, complete object, named entry, successful return state and
the source value are bound together for every register input. The final
state also fixes all other registers, the incoming stack pointer and flags. -/
theorem source_object_execution {src : String} {obj : Oak.MinimalELF.Bytes} {size : Size} {op : Op}
    (h : accepts src obj size op = true) (base : Nat) (aligned : base % 4 = 0)
    (bounded : base + 8 < 2^64) (s : State) :
    src = source size op ∧ ∃ l, let name := fromUInt8 "combine".toUTF8.data.toList
      Oak.NativeBitwiseObject.NamedFunction obj (Oak.NativeBitwiseObject.oakPrefix ++ name) l ∧
      Oak.NativeBitwiseObject.resolvedEntry l base = base ∧
      ((Oak.NativeBitwiseObject.loadBytes obj l base base l.size).bind fun code =>
        invoke (toUInt8 code) {s with pc := BitVec.ofNat 64 base}) = some (returned size op s) ∧
      Eval (context size) (inputs s) (expression op) size.width (((returned size op s).regs 0#5).toNat) := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨l, _, named, entry, bytes⟩ := Oak.NativeBitwiseObject.named_load h.2 base aligned bounded
  rw [entry] at bytes
  refine ⟨h.1, l, named, entry, ?_, result_semantics size op s⟩
  rw [bytes]
  simp only [Option.bind_some, Oak.NativeBitwiseObject.to_fromUInt8]
  exact decoded_execution size op _

end Oak.AArch64ScalarLeaf
