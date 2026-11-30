import Oak.SATSignedLookup

namespace Oak.SATPropagation.SignedLookup

/-- Populate the signed workspace of a fixed test arena from independently
supplied assignment words. Keep the old arena as the source of all inputs. -/
def fixture (l : SatLayout) (m : Array UInt32) : Array UInt32 :=
  (List.range (2*l.vars.toNat)).foldl (fun out i =>
    out.setIfInBounds (l.literal_state_at.toNat+i)
      (encode (m.getD (l.assign_at.toNat+i/2) 0) (UInt32.ofNat i))) m

/-- Insert the signed workspace into a densely specified arena, just before
its remap slots, and initialize it from the assignments. -/
def reserve (l : SatLayout) (m : Array UInt32) : Array UInt32 :=
  let cut := l.literal_state_at.toNat
  fixture l (m.extract 0 cut ++ Array.replicate (2*l.vars.toNat) 0 ++ m.extract cut m.size)

theorem size_fixture (l : SatLayout) (m : Array UInt32) : (fixture l m).size = m.size := by
  unfold fixture
  apply List.foldlRecOn (motive := fun out : Array UInt32 => out.size = m.size)
  · rfl
  · intro out h i _
    simpa using h

theorem size_reserve (l : SatLayout) (m : Array UInt32) : (reserve l m).size = m.size + 2*l.vars.toNat := by
  simp [reserve,size_fixture]
  omega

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
