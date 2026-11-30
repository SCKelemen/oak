import Oak.SATReductionHandoff
import Oak.SATSignedFixture
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.WatchReachability Oak.SATPropagation.WatchVisit.Semantics Oak.SATEnqueue

namespace ReductionHandoffChecks

set_option maxRecDepth 8192

private def l := (sat_layout 4 3 9 4 0).getD default

-- Exactly one below-mean unlocked clause is deleted. The live reason is
-- old row 2, which must slide into row 1 and retain its literal words.
private def raw : Array UInt32 := Id.run do
  let mut m : Array UInt32 := Array.replicate l.total.toNat 0
  for (index,word) in [(ST_CLAUSES,3),(ST_INITIAL,0),(ST_STORE_USED,9),(ST_TRAIL_LEN,1),(ST_NEXT_ID,4),(ST_RECORD_ON,1)] do
    m := m.setIfInBounds (l.state_at+index).toNat word
  m := m.setIfInBounds l.assign_at.toNat 1
  m := m.setIfInBounds l.literal_state_at.toNat 1
  m := m.setIfInBounds (l.literal_state_at.toNat+1) 2
  m := m.setIfInBounds l.reason_at.toNat 2
  for (start,i) in ([0,3,6] : List UInt32).zipIdx do
    m := m.setIfInBounds (l.starts_at.toNat+i) start
    m := m.setIfInBounds (l.lengths_at.toNat+i) 3
    m := m.setIfInBounds (l.ids_at.toNat+i) (i+1).toUInt32
  m := m.setIfInBounds (l.cact_at.toNat+1) 100
  for (x,i) in ([0,2,4,1,3,5,0,2,6] : List UInt32).zipIdx do
    m := m.setIfInBounds (l.store_at.toNat+i) x
  return m

private def m := ((sat_rebuild_watches_pass l raw 3 16).getD ((),#[])).2

private theorem rowsOf {a : Array UInt32}
    (count : ActiveDB.count l a = 3)
    (hdr : ∀ c : Fin 3, ActiveDB.start l a c.val.toUInt32=3*c.val ∧ ActiveDB.width l a c.val.toUInt32=3)
    (words : ∀ c i : Fin 3, varIndex (word l a c.val.toUInt32 i.val)<l.vars.toNat ∧
      (value l a (varIndex (word l a c.val.toUInt32 i.val))).toNat ≤ 2) : Rows l a := by
  have shrink (c : UInt32) (hc : c.toNat < ActiveDB.count l a) : ∃ i : Fin 3, i.val.toUInt32=c :=
    ⟨⟨c.toNat,count ▸ hc⟩,UInt32.ofNat_toNat⟩
  refine ⟨⟨by rw [count]; decide +kernel,?_,?_⟩,?_,?_⟩
  · intro c hc; obtain ⟨i,rfl⟩ := shrink c hc
    rw [(hdr i).1,(hdr i).2]; change 3*i.val+3 ≤ 9; omega
  · intro c d hc hd ne; obtain ⟨i,rfl⟩ := shrink c hc; obtain ⟨j,rfl⟩ := shrink d hd
    rw [(hdr i).1,(hdr i).2,(hdr j).1,(hdr j).2]
    have different : i.val ≠ j.val := fun eq => ne (congrArg Nat.toUInt32 eq)
    omega
  all_goals
    intro c hc i hi; obtain ⟨j,rfl⟩ := shrink c hc; rw [(hdr j).2] at hi
    first | exact (words j ⟨i,hi⟩).1 | exact (words j ⟨i,hi⟩).2

private theorem world : World l m := by
  have rows := rowsOf (a:=raw) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have layout := ActiveDB.allocated (vars:=4) (clauses:=3) (store:=9) (record:=4) (fuel:=0) raw
    (by decide +kernel) rfl (by decide +kernel)
  obtain ⟨a,run,frame,installed⟩ := rows.rebuilt layout (kept:=3) (fuel:=16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : m=a := by simp only [m,run,Option.getD_some]
  refine ⟨layout.of_size (eq ▸ frame.size),
    PropagationTrail.allocated (vars:=4) (clauses:=3) (store:=9) (record:=4) (fuel:=0) m (by decide +kernel) rfl (by decide +kernel),
    ?_,eq ▸ installed,SignedLookup.of_checks (by decide +kernel)⟩
  have singleton : trail l m = [0] := by decide +kernel
  constructor
  · decide +kernel
  all_goals intro x hx; rw [singleton,List.mem_singleton] at hx; subst x; decide +kernel

private def marked := ((sat_reduce_marks l m 16).getD ((),#[])).2
private def recorded := ((sat_delete_binary_trace l marked 16).getD (true,#[])).2
private def compacted := ((sat_compact_clauses_pass l recorded 3 16).getD ((),#[])).2
private def remapped := ((sat_remap_reasons_pass l compacted 1 16).getD ((),#[])).2
private def out := ((sat_rebuild_watches_pass l remapped 2 16).getD ((),#[])).2
private theorem calls : ReductionCalls l m marked recorded compacted remapped out 16 := by constructor <;> decide +kernel

-- Delete ID 1, retain ID 3, and update the root-trail reason to its new
-- row index. Its two watches are now the nodes encoded for that new index.
example : marked.getD l.lock_at.toNat 0 = 2 ∧ marked.getD (l.lock_at.toNat+2) 0 = 1 ∧
    (List.range 4).map (fun i => recorded.getD (l.record_at.toNat+i) 0) = [1,3,1,1] ∧
    ActiveDB.count l out = 2 ∧ ReasonRemap.reason l out 0 = 1 ∧
    out.getD (l.ids_at.toNat+1) 0 = 3 ∧ WatchInstallLists.watched l out 2 = 0 ∧
    WatchInstallLists.watched l out 3 = 2 ∧ SignedLookup.read l out 0 = 1 ∧
    SignedLookup.read l out 1 = 2 := by decide +kernel

example : World l out := by
  have sorted : ∀ i : Fin 2, Compaction.start l m i.val+Compaction.width l m i.val ≤ Compaction.start l m (i.val+1) := by decide +kernel
  have count : ActiveDB.count l m = 3 := by decide +kernel
  obtain ⟨_,_,_,_,last,actual,_,complete⟩ := allocated_reduction (vars:=4) (clauses:=3) (store:=9) (record:=4) (allocationFuel:=0)
    (fuel:=16) world (by decide +kernel) rfl (by decide +kernel)
    (fun i bound => sorted ⟨i,by rw [count] at bound; omega⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (actual.unique calls) ▸ complete

-- With printing enabled, recording returns the true host-I/O guard.
-- Such an execution cannot supply ReductionCalls.record.
private def printing := marked.setIfInBounds (l.state_at+ST_PRINT).toNat 1
example : (sat_delete_binary_trace l printing 16).map Prod.fst = some true := by decide +kernel

run_cmd do
  for name in [``ReductionCalls.unique,``reduce_delete_rebuild_framed,``reduce_delete_rebuild,``allocated_reduction] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{name} depends on nonstandard axiom {ax}"

end ReductionHandoffChecks
