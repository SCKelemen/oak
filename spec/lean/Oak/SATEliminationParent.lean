import Oak.SATEliminationPush
import Oak.SATEliminationExtend

/-! The writer's postcondition is the backward reader's actual encoded
entry and the original clause's complete literal sequence. -/
namespace Oak.SATPropagation.EliminationPush

open EliminationSpace EliminationExtend

/-- The freshly published cursor and the old cursor bound one complete
backward-readable entry. The only semantic inputs are valid source
variables and a valid pivot; the storage bounds and both decoded footers
come from the successful source writer and the production allocator. -/
theorem Appended.entry {l a b c pivot} (h : Appended l a b c pivot) (p : Physical l a.size)
    (pivotBound : (pivot/2).toNat<l.vars.toNat)
    (variables : ∀ i : Fin (lengthAt l a c).toNat,
      (a.getD (src l a c+i.val) 0 / 2).toNat < l.vars.toNat) :
    Entry l b (used l a) (lengthAt l a c) pivot (used l b) := by
  have len := h.cursor
  have fits := h.fits
  have sep := p.stack
  have noWrap := p.noWrap
  have within := p.cursor
  have assign := p.assign
  have store := p.store
  have size := h.size
  refine ⟨len.symm,by omega,by omega,?_,?_,by omega,by omega,pivotBound,?_⟩
  · rw [show l.elim_at.toNat + (used l b).toNat - 1 = dst l a + (lengthAt l a c).toNat + 1 from by unfold dst;omega]
    exact h.widthAt
  · rw [show l.elim_at.toNat + (used l b).toNat - 2 = dst l a + (lengthAt l a c).toNat from by unfold dst;omega]
    exact h.pivotAt
  · intro i; rw [h.words _ i.isLt]; exact variables i

/-- Decode the payload as the checker does. List equality includes
ordering, repeats, and literal polarity. -/
theorem Appended.clause {l a b c pivot} (h : Appended l a b c pivot) :
    SATModel.rawClause b (dst l a) (lengthAt l a c).toNat =
      SATModel.rawClause a (src l a c) (lengthAt l a c).toNat := by
  unfold SATModel.rawClause
  apply List.map_congr_left
  intro i slot
  exact h.words i (List.mem_range.mp slot)

/-- The downstream consumer can use an actual admitted source call directly. -/
theorem parent_entry {l a b c pivot f} (p : Physical l a.size)
    (source : (startAt l a c).toNat+(lengthAt l a c).toNat≤l.store_cap.toNat)
    (pivotBound : (pivot/2).toNat<l.vars.toNat)
    (variables : ∀ i : Fin (lengthAt l a c).toNat,
      (a.getD (src l a c+i.val) 0 / 2).toNat < l.vars.toNat)
    (run : sat_push_eliminated l a c pivot f=some (true,b)) :
    Entry l b (used l a) (lengthAt l a c) pivot (used l b) ∧
      SATModel.rawClause b (dst l a) (lengthAt l a c).toNat =
        SATModel.rawClause a (src l a c) (lengthAt l a c).toNat := by
  have h := of_run p source run
  exact ⟨h.entry p pivotBound variables,h.clause⟩

end Oak.SATPropagation.EliminationPush
