import Oak.AArch64ConditionProvenance

/-! A register-resident Oak comparison selecting its two operands. The CMP
decoder, NZCV arithmetic, and encoded Arm ASL select are shared with the
assembler model. At W width, writing the result clears the upper half of Xd.
The object check supplies two unshifted register instructions. Their inputs
are the original register values; spills, preceding computations, fetch,
and the return instruction lie outside this two-instruction execution. -/

namespace Oak.AArch64RegisterSelect

open Oak.AArch64BranchExecution (State Registers readX)
open Oak.AArch64ConditionProvenance
open Oak.ArmASL (conditionalSelect)
open Oak.AssemblerSemantics (condHolds Cond flagsOf lo_holds_iff hi_holds_iff signed_lt_flags signed_le_flags signed_gt_flags signed_ge_flags)

inductive Relation | lt | le | gt | ge deriving DecidableEq, Repr

def Relation.compare (rel : Relation) (signed : Bool) : Compare :=
  match signed, rel with
  | false, .lt => .ult | false, .le => .ule | false, .gt => .ugt | false, .ge => .uge
  | true, .lt => .slt | true, .le => .sle | true, .gt => .sgt | true, .ge => .sge

/-- Only CSEL, excluding the neighboring CSINC, CSINV and CSNEG rows. -/
def decodeSelect (word : BitVec 32) : Option (Width × BitVec 4 × BitVec 5 × BitVec 5 × BitVec 5) :=
  let fields := (word.extractLsb' 12 4, word.extractLsb' 0 5, word.extractLsb' 5 5, word.extractLsb' 16 5)
  let tag := word &&& 0xffe00c00#32
  if tag == 0x1a800000 then some (.w32, fields)
  else if tag == 0x9a800000 then some (.x64, fields)
  else none

/-- The order conditions on Arm subtraction flags, by the signed-overflow and
unsigned-carry laws. The certificate for concrete words uses kernel reduction. -/
private theorem order_flags (w : Width) (rel : Relation) (signed : Bool) (a b : BitVec w.bits) :
    (rel.compare signed).condition.holds (Oak.ArmASL.subFlags a b) = predicate (rel.compare signed) a b := by
  rw [Oak.ArmASL.subFlags_eq_flagsOf (by cases w <;> decide)]
  change condHolds _ a b = _
  cases signed
  · have low : condHolds .lo a b = a.ult b := Bool.eq_iff_iff.mpr (lo_holds_iff a b)
    have high : condHolds .hi a b = b.ult a := Bool.eq_iff_iff.mpr (hi_holds_iff a b)
    cases rel
    · exact low
    · rw [show predicate (Relation.le.compare false) a b = !(b.ult a) from rfl, ← high]
      change condHolds .ls a b = !(condHolds .hi a b)
      cases hc : (flagsOf a b).c <;> cases hz : (flagsOf a b).z <;> simp [condHolds, Cond.holds, hc, hz]
    · exact high
    · rw [show predicate (Relation.ge.compare false) a b = !(a.ult b) from rfl, ← low]
      simp [Relation.compare, Compare.condition, condHolds, Cond.holds]
  · cases rel
    · exact signed_lt_flags a b
    · exact signed_le_flags a b
    · exact signed_gt_flags a b
    · exact signed_ge_flags a b

def writeResult (regs : Registers) (rd : BitVec 5) (v : BitVec 64) : Registers :=
  fun i => if rd != 31 && i == rd then v else regs i

def execute (cmp sel : BitVec 32) (s : State) : Option State := do
  let s' ← stepCmp cmp s
  let (w, code, rd, yes, no) ← decodeSelect sel
  let v := conditionalSelect code s'.flags false false (operand w s'.regs yes) (operand w s'.regs no)
  return { s' with pc := s'.pc + 4, regs := writeResult s'.regs rd (v.zeroExtend 64) }

/-- The source arms are either (a,b) or (b,a), both read before a destination write. -/
def sourceSelect {n : Nat} (op : Compare) (rev : Bool) (a b : BitVec n) : BitVec n :=
  if predicate op a b then (if rev then b else a) else (if rev then a else b)

def expected (w : Width) (op : Compare) (rev : Bool) (rd rn rm : BitVec 5) (s : State) : State :=
  let v := sourceSelect op rev (operand w s.regs rn) (operand w s.regs rm)
  { pc := s.pc + 8, flags := (compareState w rn rm s).flags, regs := writeResult s.regs rd (v.zeroExtend 64) }

def checkPair (w : Width) (op : Compare) (rev : Bool) (rd rn rm : BitVec 5) (cmp sel : BitVec 32) : Bool :=
  decide (rd ≠ 31#5 ∧ decodeCmp cmp = some (w, rn, rm) ∧
    decodeSelect sel = some (w, Oak.ArmASL.Cond.encode op.condition, rd,
      if rev then rm else rn, if rev then rn else rm))

/-- Full post-state including final NZCV, PC, zero extension and the frame of all other registers.
There are no distinctness premises on the destination and inputs. -/
theorem checked_pair (w : Width) (rel : Relation) (signed rev : Bool) (rd rn rm : BitVec 5)
    (cmp sel : BitVec 32) (h : checkPair w (rel.compare signed) rev rd rn rm cmp sel = true) (s : State) :
    execute cmp sel s = some (expected w (rel.compare signed) rev rd rn rm s) := by
  obtain ⟨_, hc, hs⟩ := of_decide_eq_true h
  simp only [execute, stepCmp, hc, hs, Option.map_some, Bind.bind, Option.bind, compareState,
    expected, conditionalSelect, ← Oak.ArmASL.holds_eq_ConditionHolds, order_flags]
  cases rev <;> simp [sourceSelect, BitVec.add_assoc]

/-- Min/max expressed by strict signed or unsigned order. Equal inputs yield the same word. -/
def extremum {n : Nat} (signed smallest : Bool) (a b : BitVec n) : BitVec n :=
  if (if signed then a.slt b else a.ult b) then (if smallest then a else b) else (if smallest then b else a)

def Relation.selectsMin (rel : Relation) (rev : Bool) : Bool :=
  match rel with | .lt | .le => !rev | .gt | .ge => rev

theorem source_extremum {n : Nat} (rel : Relation) (signed rev : Bool) (a b : BitVec n) :
    sourceSelect (rel.compare signed) rev a b = extremum signed (rel.selectsMin rev) a b := by
  by_cases equal : a = b
  · subst b
    simp [sourceSelect, extremum]
  · have hu : a.toNat ≠ b.toNat := fun e => equal (BitVec.eq_of_toNat_eq e)
    have hs : a.toInt ≠ b.toInt := fun e => equal (BitVec.toInt_inj.mp e)
    have urev : b.ult a = !a.ult b := by
      simp only [BitVec.ult, ← decide_not, decide_eq_decide]
      omega
    have srev : b.slt a = !a.slt b := by
      simp only [BitVec.slt, ← decide_not, decide_eq_decide]
      omega
    cases signed
    · cases h : a.ult b <;> cases rel <;> cases rev <;>
        simp [sourceSelect, Relation.compare, predicate, Relation.selectsMin, extremum, urev, h]
    · cases h : a.slt b <;> cases rel <;> cases rev <;>
        simp [sourceSelect, Relation.compare, predicate, Relation.selectsMin, extremum, srev, h]

theorem checked_extremum (w : Width) (rel : Relation) (signed rev : Bool) (rd rn rm : BitVec 5)
    (cmp sel : BitVec 32) (h : checkPair w (rel.compare signed) rev rd rn rm cmp sel = true) (s : State) :
    (execute cmp sel s).map (fun out => readX out.regs rd) =
      some ((extremum signed (rel.selectsMin rev) (operand w s.regs rn) (operand w s.regs rm)).zeroExtend 64) := by
  have hd : rd ≠ 31#5 := (of_decide_eq_true h).1
  simp [checked_pair _ _ _ _ _ _ _ _ _ h, expected, readX, writeResult, hd, source_extremum]

end Oak.AArch64RegisterSelect
