import Oak.CNFEmissionExtracted

/-! Extracted from the checked equality loop and its clause-mode apply arm. -/
namespace Oak.CNFEqualityExtracted
open Oak.CNFEmission
set_option linter.unusedVariables false

def OP_XOR : UInt32 := (2 : UInt32)

def STATE_MODE : UInt32 := (3 : UInt32)

def apply (l : Layout) (mem : Array UInt32) (op : UInt32) (x0 : UInt32) (y0 : UInt32) (fuel : Nat) : Option (UInt32 × Array UInt32) := do
  let (r1, mem) ← cnf_apply l mem op x0 y0 fuel
  pure (r1, mem)

def bdd_not (l : Layout) (mem : Array UInt32) (a : UInt32) (fuel : Nat) : Option (UInt32 × Array UInt32) := do
  pure ((a ^^^ (1 : UInt32)), mem)

def cnf_equality_width.loop1 (left : Bits) (right : Bits) (i : UInt32) : Nat → Option (UInt32)
  | 0 => none
  | fuel + 1 => do
    if ((decide (i > (0 : UInt32))) && ((left.at_.getD (i - (1 : UInt32)).toNat (0 : UInt32)) == (right.at_.getD (i - (1 : UInt32)).toNat (0 : UInt32)))) then do
      let i := (i - (1 : UInt32))
      cnf_equality_width.loop1 left right i fuel
    else pure i

def cnf_equality_width (left : Bits) (right : Bits) (w : UInt32) (fuel : Nat) : Option (UInt32) := do
  let i : UInt32 := w
  let i ← cnf_equality_width.loop1 left right i fuel
  pure i

def bit_equality.loop1 (l : Layout) (mem : Array UInt32) (left : Bits) (right : Bits) (eq : UInt32) (i : UInt32) (stop : Bool) : Nat → Option (Array UInt32 × UInt32 × UInt32 × Bool)
  | 0 => none
  | fuel + 1 => do
    if ((decide (i > (0 : UInt32))) && (!stop)) then do
      let i := (i - (1 : UInt32))
      let (r4, mem) ← apply l mem OP_XOR (left.at_.getD i.toNat (0 : UInt32)) (right.at_.getD i.toNat (0 : UInt32)) fuel
      let (r5, mem) ← bdd_not l mem r4 fuel
      let (r6, mem) ← apply l mem OP_AND eq r5 fuel
      let eq := r6
      let (r7, mem) ← exceeded l mem fuel
      let stop := r7
      bit_equality.loop1 l mem left right eq i stop fuel
    else pure (mem, eq, i, stop)

def bit_equality (l : Layout) (mem : Array UInt32) (bare : UInt32) (left : Bits) (right : Bits) (w : UInt32) (fuel : Nat) : Option (UInt32 × Array UInt32) := do
  let eq : UInt32 := BDD_TRUE
  let (r1, mem) ← exceeded l mem fuel
  let r2 ← (
    if (((mem.getD (l.state_at + STATE_MODE).toNat (0 : UInt32)) == (1 : UInt32)) && (!r1)) then (do
      let r3 ← cnf_equality_width left right w fuel
      pure r3)
    else (do
      pure w))
  let i : UInt32 := r2
  let stop : Bool := false
  let (mem, eq, i, stop) ← bit_equality.loop1 l mem left right eq i stop fuel
  let (r8, mem) ← (
    if stop then (do
      pure (eq, mem))
    else (do
      let (r9, mem) ← (
        if (bare == (1 : UInt32)) then (do
          let (r10, mem) ← bdd_not l mem eq fuel
          pure (r10, mem))
        else (do
          pure (eq, mem)))
      pure (r9, mem)))
  pure (r8, mem)

def full_bit_equality.loop1 (l : Layout) (mem : Array UInt32) (left : Bits) (right : Bits) (eq : UInt32) (i : UInt32) (stop : Bool) : Nat → Option (Array UInt32 × UInt32 × UInt32 × Bool)
  | 0 => none
  | fuel + 1 => do
    if ((decide (i > (0 : UInt32))) && (!stop)) then do
      let i := (i - (1 : UInt32))
      let (r1, mem) ← apply l mem OP_XOR (left.at_.getD i.toNat (0 : UInt32)) (right.at_.getD i.toNat (0 : UInt32)) fuel
      let (r2, mem) ← bdd_not l mem r1 fuel
      let (r3, mem) ← apply l mem OP_AND eq r2 fuel
      let eq := r3
      let (r4, mem) ← exceeded l mem fuel
      let stop := r4
      full_bit_equality.loop1 l mem left right eq i stop fuel
    else pure (mem, eq, i, stop)

def full_bit_equality (l : Layout) (mem : Array UInt32) (bare : UInt32) (left : Bits) (right : Bits) (w : UInt32) (fuel : Nat) : Option (UInt32 × Array UInt32) := do
  let eq : UInt32 := BDD_TRUE
  let i : UInt32 := w
  let stop : Bool := false
  let (mem, eq, i, stop) ← full_bit_equality.loop1 l mem left right eq i stop fuel
  let (r5, mem) ← (
    if stop then (do
      pure (eq, mem))
    else (do
      let (r6, mem) ← (
        if (bare == (1 : UInt32)) then (do
          let (r7, mem) ← bdd_not l mem eq fuel
          pure (r7, mem))
        else (do
          pure (eq, mem)))
      pure (r6, mem)))
  pure (r5, mem)

end Oak.CNFEqualityExtracted
