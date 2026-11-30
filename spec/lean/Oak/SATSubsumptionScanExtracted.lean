import Oak.SATSubsumption

/-! Generated from the checked subsumption candidate and its complete-scan reference.
The host-writing strengthening continuation is an explicit parameter. -/
namespace Oak.SATPropagation
set_option linter.unusedVariables false

section
variable (sat_strengthen : SatLayout → Array UInt32 → UInt32 → UInt32 → UInt32 → Nat → Option (Unit × Array UInt32))

def ST_SUBSUMED : UInt32 := (32 : UInt32)

def sat_scan_candidate.loop1 (l : SatLayout) (mem : Array UInt32) (dstart : UInt32) (dlen : UInt32) (len : UInt32) (hits : UInt32) (flips : UInt32) (flipped : UInt32) (m : UInt32) : Nat → Option (UInt32 × UInt32 × UInt32 × UInt32)
  | 0 => none
  | fuel + 1 => do
    if (decide (m < dlen)) then do
      let q : UInt32 := (mem.getD ((l.store_at + dstart) + m).toNat (0 : UInt32))
      let mark : UInt32 := (mem.getD (l.seen_at + (q / (2 : UInt32))).toNat (0 : UInt32))
      let (hits, flips, flipped, m) ← (if (mark == ((1 : UInt32) + (q % (2 : UInt32)))) then (do
          let hits := (hits + (1 : UInt32))
          pure (hits, flips, flipped, m))
        else (do
          let r1 ← sat_subsumption_shortfall hits dlen m len fuel
          let m ← (if r1 then (do
              let m := (dlen - (1 : UInt32))
              pure m)
            else (do
              pure m))
          let (flips, flipped) ← (if (mark != (0 : UInt32)) then (do
              let flips := (flips + (1 : UInt32))
              let flipped := q
              pure (flips, flipped))
            else (do
              pure (flips, flipped)))
          pure (hits, flips, flipped, m)))
      let m := (m + (1 : UInt32))
      sat_scan_candidate.loop1 l mem dstart dlen len hits flips flipped m fuel
    else pure (hits, flips, flipped, m)

def sat_scan_candidate (l : SatLayout) (mem : Array UInt32) (dstart : UInt32) (dlen : UInt32) (len : UInt32) (fuel : Nat) : Option (Unit × Array UInt32) := do
  let hits : UInt32 := (0 : UInt32)
  let flips : UInt32 := (0 : UInt32)
  let flipped : UInt32 := (0 : UInt32)
  let m : UInt32 := (0 : UInt32)
  let (hits, flips, flipped, m) ← sat_scan_candidate.loop1 l mem dstart dlen len hits flips flipped m fuel
  pure ((), mem)

def sat_full_candidate.loop1 (l : SatLayout) (mem : Array UInt32) (dstart : UInt32) (dlen : UInt32) (hits : UInt32) (flips : UInt32) (flipped : UInt32) (m : UInt32) : Nat → Option (UInt32 × UInt32 × UInt32 × UInt32)
  | 0 => none
  | fuel + 1 => do
    if (decide (m < dlen)) then do
      let q : UInt32 := (mem.getD ((l.store_at + dstart) + m).toNat (0 : UInt32))
      let mark : UInt32 := (mem.getD (l.seen_at + (q / (2 : UInt32))).toNat (0 : UInt32))
      let (hits, flips, flipped) ← (if (mark == ((1 : UInt32) + (q % (2 : UInt32)))) then (do
          let hits := (hits + (1 : UInt32))
          pure (hits, flips, flipped))
        else (do
          let (flips, flipped) ← (if (mark != (0 : UInt32)) then (do
              let flips := (flips + (1 : UInt32))
              let flipped := q
              pure (flips, flipped))
            else (do
              pure (flips, flipped)))
          pure (hits, flips, flipped)))
      let m := (m + (1 : UInt32))
      sat_full_candidate.loop1 l mem dstart dlen hits flips flipped m fuel
    else pure (hits, flips, flipped, m)

def sat_full_candidate (l : SatLayout) (mem : Array UInt32) (dstart : UInt32) (dlen : UInt32) (len : UInt32) (fuel : Nat) : Option (Unit × Array UInt32) := do
  let hits : UInt32 := (0 : UInt32)
  let flips : UInt32 := (0 : UInt32)
  let flipped : UInt32 := (0 : UInt32)
  let m : UInt32 := (0 : UInt32)
  let (hits, flips, flipped, m) ← sat_full_candidate.loop1 l mem dstart dlen hits flips flipped m fuel
  pure ((), mem)

def sat_candidate_charge (l : SatLayout) (mem : Array UInt32) (work : UInt32) (dlen : UInt32) (fuel : Nat) : Option (UInt32 × Array UInt32) := do
  let work := (work + dlen)
  pure (work, mem)

def sat_candidate_action (l : SatLayout) (mem : Array UInt32) (d : UInt32) (c : UInt32) (len : UInt32) (dlen : UInt32) (hits : UInt32) (flips : UInt32) (flipped : UInt32) (any_marked : Bool) (fuel : Nat) : Option (Bool × Array UInt32) := do
  let (mem, any_marked) ← (if (hits == len) then (do
      let mem := mem.setIfInBounds (l.lock_at + d).toNat (2 : UInt32)
      let any_marked := true
      let (r1, mem) ← sat_state l mem ST_SUBSUMED fuel
      let (r2, mem) ← sat_set l mem ST_SUBSUMED (r1 + (1 : UInt32)) fuel
      pure (mem, any_marked))
    else (do
      let (r3, mem) ← sat_state l mem ST_CLAUSES fuel
      let (r4, mem) ← sat_state l mem ST_STORE_USED fuel
      let room : Bool := ((decide (r3 < l.clause_cap)) && (decide ((r4 + dlen) <= l.store_cap)))
      let (mem, any_marked) ← (if ((((hits + (1 : UInt32)) == len) && (flips == (1 : UInt32))) && room) then (do
          let (r5, mem) ← sat_strengthen l mem d c flipped fuel
          let any_marked := true
          pure (mem, any_marked))
        else (do
          pure (mem, any_marked)))
      pure (mem, any_marked)))
  pure (any_marked, mem)

end
end Oak.SATPropagation
