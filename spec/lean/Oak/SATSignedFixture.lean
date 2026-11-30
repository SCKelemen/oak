import Oak.SATSignedLookup

namespace Oak.SATPropagation.SignedLookup

/-- Populate the signed workspace of a fixed test arena from independently
supplied assignment words. Keep the old arena as the source of all inputs. -/
def fixture (l : SatLayout) (m : Array UInt32) : Array UInt32 :=
  (List.range (2*l.vars.toNat)).foldl (fun out i =>
    out.setIfInBounds (l.literal_state_at.toNat+i)
      (encode (m.getD (l.assign_at.toNat+i/2) 0) (UInt32.ofNat i))) m

/-- Finite checker for concrete arenas, including arenas with noncanonical or
eliminated assignments outside their active clause database. -/
def checks (l : SatLayout) (m : Array UInt32) : Bool :=
  (List.range (2*l.vars.toNat)).all fun i =>
    let p := UInt32.ofNat i
    read l m p == encode (m.getD (l.assign_at.toNat+SATEnqueue.varIndex p) 0) p

theorem of_checks {l m} (h : checks l m = true) : Coherent l m := by
  intro lit valid
  have inRange : lit.toNat ∈ List.range (2*l.vars.toNat) := by
    simp only [List.mem_range]; unfold SATEnqueue.varIndex at valid; omega
  have eq := (List.all_eq_true.mp h) lit.toNat inRange
  simpa only [UInt32.ofNat_toNat,beq_iff_eq] using eq
end Oak.SATPropagation.SignedLookup
