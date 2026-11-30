-- Binary BDD apply's child-return protocol. The key K carries the parked
-- operation, canonical operands and top variable. Lookup and publication
-- are arbitrary effectful callbacks so their order and inputs are observable.
namespace Oak.BddApplyReturn

inductive Frame (A K : Type) where
  | fresh (arg : A)
  | low (key : K) (high : A) (lowSlot : UInt32)
  | high (key : K) (lowSlot highSlot : UInt32)
deriving Repr

abbrev Stack (A K : Type) := List (Frame A K)
abbrev Machine (A K S : Type) := Stack A K × UInt32 × S
abbrev Lookup (A K S : Type) := A → S → Sum UInt32 (K × A × A) × S
abbrev Publish (K S : Type) := K → UInt32 → UInt32 → S → UInt32 × S

private def deliver (r : UInt32) : Stack A K → Stack A K
  | .low k hi _ :: xs => .low k hi r :: xs
  | .high k lo _ :: xs => .high k lo r :: xs
  | xs => xs

-- Phase zero looks up the call, phase one starts its high child, and
-- phase two publishes the node. Carry selects the register representation.
-- Unwritten slots can contain arbitrary values from an earlier stack use.
def step (carry : Bool) (lookup : Lookup A K S) (publish : Publish K S) (unused : UInt32) :
    Machine A K S → Machine A K S
  | ([], r, s) => ([], r, s)
  | (.fresh a :: xs, r, s) =>
    match lookup a s with
    | (.inl edge, s') => (if carry then xs else deliver edge xs, edge, s')
    | (.inr (k, lo, hi), s') => (.fresh lo :: .low k hi unused :: xs, r, s')
  | (.low k hi slot :: xs, r, s) =>
    (.fresh hi :: .high k (if carry then r else slot) unused :: xs, r, s)
  | (.high k lo slot :: xs, r, s) =>
    let (edge, s') := publish k lo (if carry then r else slot) s
    (if carry then xs else deliver edge xs, edge, s')

-- The saved low result is live for the entire high subtree. A pending
-- child result becomes observable on the step that resumes its parent.
private inductive Parked : Stack A K → Stack A K → Prop where
  | nil : Parked [] []
  | fresh : Parked xs ys → Parked (.fresh a :: xs) (.fresh a :: ys)
  | low : Parked xs ys → Parked (.low k hi old :: xs) (.low k hi new :: ys)
  | high : Parked xs ys → Parked (.high k lo old :: xs) (.high k lo new :: ys)

private theorem Parked.depth (h : Parked xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

private inductive Ready : Stack A K → Stack A K → UInt32 → Prop where
  | nil : Ready [] [] r
  | fresh : Parked xs ys → Ready (.fresh a :: xs) (.fresh a :: ys) r
  | low : Parked xs ys → Ready (.low k hi r :: xs) (.low k hi new :: ys) r
  | high : Parked xs ys → Ready (.high k lo r :: xs) (.high k lo new :: ys) r

private theorem delivered (h : Parked xs ys) (r : UInt32) : Ready (deliver r xs) ys r := by
  cases h with
  | nil => exact .nil
  | fresh h => exact .fresh h
  | low h => exact .low h
  | high h => exact .high h

inductive Related : Machine A K S → Machine A K S → Prop where
  | mk : Ready xs ys r → Related (xs, r, s) (ys, r, s)

theorem initial (a : A) (s : S) :
    Related (K := K) ([.fresh a], 0, s) ([.fresh a], 0, s) := .mk (.fresh .nil)

theorem step_related (lookup : Lookup A K S) (publish : Publish K S)
    (oldSlot newSlot : UInt32) (h : Related x y) :
    Related (step false lookup publish oldSlot x) (step true lookup publish newSlot y) := by
  cases h with
  | mk h =>
    cases h with
    | nil => exact .mk .nil
    | fresh h =>
      simp only [step]
      split
      · exact .mk (delivered h _)
      · exact .mk (.fresh (.low h))
    | low h => exact .mk (.fresh (.high h))
    | high h =>
      simp only [step]
      exact .mk (delivered h _)

-- Equal depth gives the same empty-stack and stack-capacity checks.
theorem observe (h : Related x y) :
    x.2 = y.2 ∧ x.1.length = y.1.length := by
  cases h with
  | mk h =>
    cases h with
    | nil => exact ⟨rfl, rfl⟩
    | fresh h | low h | high h => exact ⟨rfl, congrArg Nat.succ h.depth⟩

def run (carry : Bool) (lookup : Lookup A K S) (publish : Publish K S) (unused : Nat → UInt32) :
    Nat → Machine A K S → Machine A K S
  | 0, m => m
  | n+1, m => run carry lookup publish unused n (step carry lookup publish (unused n) m)

theorem run_related (lookup : Lookup A K S) (publish : Publish K S)
    (oldSlots newSlots : Nat → UInt32) (n : Nat) (h : Related x y) :
    Related (run false lookup publish oldSlots n x) (run true lookup publish newSlots n y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih (step_related lookup publish _ _ h)

-- Any finite number of transitions preserves the externally carried value,
-- the callback state (including its trace), and the exact live stack depth.
theorem prefix_observations (lookup : Lookup A K S) (publish : Publish K S)
    (oldSlots newSlots : Nat → UInt32) (n : Nat)
    (a : A) (s : S) :
    let start : Machine A K S := ([.fresh a], 0, s)
    let old := run false lookup publish oldSlots n start
    let new := run true lookup publish newSlots n start
    old.2 = new.2 ∧ old.1.length = new.1.length :=
  observe (run_related lookup publish oldSlots newSlots n (initial a s))

end Oak.BddApplyReturn
