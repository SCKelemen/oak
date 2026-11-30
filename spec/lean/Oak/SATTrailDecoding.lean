import Oak.SATEnqueue
import Oak.SATModelSoundness

/-! Physical clause and trail decoding shared by watch propagation and rollback. -/
namespace Oak.SATPropagation.WatchVisit.Semantics

/-- Natural address of an assignment entry. A zero code leaves the variable free. -/
def value (l : SatLayout) (m : Array UInt32) (v : Nat) := m.getD (l.assign_at.toNat + v) 0

/-- Independent decoding of the clause with this physical clause index. -/
def clauseAt (l : SatLayout) (m : Array UInt32) (c : UInt32) : RupCheck.Clause :=
  let start := m.getD (l.starts_at.toNat + c.toNat) 0
  let width := m.getD (l.lengths_at.toNat + c.toNat) 0
  (SATModel.rawClause m (l.store_at.toNat + start.toNat) width.toNat).map SATModel.literal

/-- Every live assignment has a matching literal at a published trail index.
Eliminated and unassigned variables impose no requirement. -/
def TrailCovers (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ v, v < l.vars.toNat → (value l m v = 1 ∨ value l m v = 2) →
    ∃ i, i < (SATEnqueue.trailCount l m).toNat ∧
      let entry := m.getD (SATEnqueue.trailSlot l i) 0
      SATEnqueue.varIndex entry = v ∧ SATEnqueue.assignedValue entry = value l m v

end Oak.SATPropagation.WatchVisit.Semantics
