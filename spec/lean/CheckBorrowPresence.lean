import Oak.BorrowPresence

open Oak.BorrowPresence

private def descriptor (mask : Nat) (i : Fin 3) : Bool := mask.testBit i.val

private def children (edges : Nat) (i : Fin 3) : List (Fin 3) :=
  (List.finRange 3).filter fun j => edges.testBit (3 * i.val + j.val)

private def presence (edges mask : Nat) : Facts (Fin 3) :=
  solve (List.finRange 3) (graphStep (descriptor mask) (children edges))

example (edges mask : Nat) (root : Fin 3) :
    presence edges mask root = true ↔ Carries (descriptor mask) (children edges) root :=
  graph_exact _ List.mem_finRange _ _ root

/-- Output one bit for each edge mask, descriptor mask, and root, in that order.
The Go checker constructs the corresponding records from the same masks. -/
def main : IO Unit := do
  let mut answers := ""
  for edges in [:512] do
    for mask in [:8] do
      let marked := presence edges mask
      for root in List.finRange 3 do
        answers := answers.push (if marked root then '1' else '0')
  IO.println answers
