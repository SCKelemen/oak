import Lean.Data.Json
import Oak.BorrowSources

open Oak.BorrowSources Oak.BorrowPresence

/-- Each Go fixture supplies a finite checked type graph. Indices name
ordinary storage nodes and nominal bodies; roots name the requested queries. -/
private structure Fixture where
  nodes : Array (List Nat)
  roots : List Nat
  width : Nat
  deriving Lean.FromJson

private def decode (n width : Nat) (row : List Nat) : Except String (Rule (Fin n)) := do
  let node := fun j => if h : j < n then Except.ok (⟨j,h⟩ : Fin n) else .error "invalid node"
  match row with
  | [0] => return .owned
  | [1] => return .descriptor
  | [2, i] => return .parameter i
  | 3 :: children => return .fields (← children.mapM node)
  | 4 :: body :: args =>
    if args.length > width then throw "too many nominal arguments"
    return .apply (← node body) (← args.mapM node)
  | _ => throw "unknown storage node"

/-- Keep the list of positive facts and stop when a complete pass adds none. -/
private def saturate [BEq α] [LawfulBEq α] [DecidableEq α] (states : List α) (f : Facts α → Facts α)
    (marked : List α) : Nat → List α
  | 0 => marked
  | n+1 =>
    let next := states.filter (advance f marked.contains)
    if next = marked then marked else saturate states f next n

private theorem saturation_eq [BEq α] [LawfulBEq α] [DecidableEq α] (states : List α) (covers : ∀ s, s ∈ states)
    (f : Facts α → Facts α) (marked : List α) (n : Nat) :
    (saturate states f marked n).contains = iterate f n marked.contains := by
  have fixed (s : Facts α) (h : advance f s = s) (i : Nat) : iterate f i s = s := by
    induction i with
    | zero => rfl
    | succ i ih => simpa only [iterate, h] using ih
  induction n generalizing marked with
  | zero => rfl
  | succ n ih =>
    let next := states.filter (advance f marked.contains)
    have step : next.contains = advance f marked.contains := by
      funext x
      simp [next, covers]
    change (if next = marked then marked else saturate states f next n).contains =
      iterate f n (advance f marked.contains)
    by_cases h : next = marked
    · rw [if_pos h, ← step, h]
      rw [h] at step
      exact (fixed _ step.symm n).symm
    · rw [if_neg h, ← step]
      exact ih next

private def contexts (width : Nat) : List (Context width) :=
  .caller :: .owned :: (List.finRange width).map .argument

private def states (n width : Nat) := (List.finRange n).flatMap fun i => (contexts width).map (i, ·)

private theorem covers (s : Fin n × Context width) : s ∈ states n width := by
  obtain ⟨x, c⟩ := s
  cases c <;> simp [states, contexts]

private def query (rule : Fin n → Rule (Fin n)) (width mask : Nat) : Facts (Fin n × Context width) :=
  let all := states n width
  (saturate all (transfer rule (fun i => mask.testBit i)) [] all.length).contains

example (rule : Fin n → Rule (Fin n)) (width mask : Nat) (x : Fin n)
    (fits : ∀ y body args, rule y = .apply body args → args.length ≤ width) :
    query rule width mask (x,.caller) = true ↔ ∃ fuel, eval rule fuel x (fun i => mask.testBit i) = true := by
  unfold query
  rw [saturation_eq _ covers]
  change solve (states n width) _ _ = true ↔ _
  exact solve_exact rule _ _ covers fits x .caller

private def runFixture (f : Fixture) : Except String String := do
  let n := f.nodes.size
  let rules ← f.nodes.mapM (decode n f.width)
  if h : n ≠ rules.size then throw "incomplete storage graph" else
    let mut out := ""
    for mask in [:2^f.width] do
      let marked := query (n := n) (fun x => rules[x.val]'(by have := x.isLt; omega)) f.width mask
      for r in f.roots do
        if h : r < n then
          out := out.push (if marked (⟨r,h⟩,.caller) then '1' else '0')
        else throw "invalid query root"
    return out

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match Lean.Json.parse line >>= Lean.fromJson? >>= runFixture with
    | .ok bits => IO.println bits
    | .error msg => throw (IO.userError msg)
