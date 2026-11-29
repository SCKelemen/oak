import Oak.Shifts

open Oak.Shifts

/-- Observe an omitted root separately from one that evaluates to false.
The two shift directions have the same range test. -/
def main : IO Unit := do
  let mut rows := ""
  for w in [8, 16, 32, 64] do
    let counts := if w == 8 then List.range 256 else [0, 1, w-1, w, w+1, 2^w-1]
    for _ in [:2] do
      for n in counts do
        let count := BitVec.ofNat w n
        for folded in [none, some count] do
          for reached in [false, true] do
            let c := match shiftTrapGuard folded count with
            | none => '-'
            | some trap => if reached && trap then '1' else '0'
            rows := rows.push c
  IO.println rows
