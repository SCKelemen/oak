import Oak.SATWatchLoadState
import Oak.SATWatchRebuild

/-! Logical clause insertion for the physical bump-store representation. -/
namespace Oak.SATPropagation.WatchLoad

open Oak WatchVisit.Semantics

/-- The logical words presented to insertion, in their exact scratch order. -/
abbrev scratchClause (l : SatLayout) (m : Array UInt32) (n : UInt32) : RupCheck.Clause :=
  (SATModel.rawClause m l.learnt_at.toNat n.toNat).map SATModel.literal

structure Inserted (l : SatLayout) (m out : Array UInt32) (n added : UInt32) : Prop where
  oldCount : ActiveDB.count l m = added.toNat
  count : ActiveDB.count l out = added.toNat+1
  prior : ∀ c, c.toNat < ActiveDB.count l m → clauseAt l out c = clauseAt l m c
  newClause : clauseAt l out added = scratchClause l m n
  assign : ∀ v, v < l.vars.toNat → get l out .assign v = get l m .assign v
  seen : ∀ v, v < l.vars.toNat → get l out .seen v = get l m .seen v
  scratch : ∀ i, i < n.toNat → get l out .scratch i = get l m .scratch i

/-- The new live prefix contains all prior clauses and exactly the copied
clause. This also characterizes insertion of an empty or duplicate clause. -/
theorem Inserted.models {l m out n c} (h : Inserted l m out n c) (a : RupCheck.Assignment) :
    ActiveDB.Models l out a ↔ ActiveDB.Models l m a ∧ RupCheck.SatisfiesClause a (scratchClause l m n) := by
  constructor
  · intro all
    refine ⟨fun d hd => h.prior d hd ▸ all d (by rw [h.count]; rw [h.oldCount] at hd; omega),?_⟩
    rw [← h.newClause]; exact all _ (by rw [h.count]; omega)
  · rintro ⟨old,new⟩ d hd
    by_cases same : d=c
    · subst d; rwa [h.newClause]
    · have ne : d.toNat ≠ c.toNat := fun eq => same (UInt32.toNat_inj.mp eq)
      rw [h.count] at hd
      have prior : d.toNat < ActiveDB.count l m := by rw [h.oldCount]; omega
      rw [h.prior _ prior]; exact old _ prior

/-- No variable changes value during insertion. For any total assignment
the new completing valuations are precisely the old ones satisfying the
normalized scratch row. -/
theorem Inserted.completes {l m out n c} (h : Inserted l m out n c) (a : RupCheck.Assignment) :
    ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a ∧ RupCheck.SatisfiesClause a (scratchClause l m n) := by
  have ext : Extends l out a ↔ Extends l m a := forall_congr' (fun v => forall_congr' (fun hv => by
    change (_ ∧ _) ↔ (_ ∧ _)
    have frame : value l out v = value l m v := h.assign v hv
    rw [frame]))
  simp only [ActiveDB.Completes,ext,h.models,and_assoc]

/-- The physical scratch used by the following unit action is exactly the
singleton in the indexed output clause. The returned physical row index
identifies its enqueue reason. -/
theorem Inserted.unitClause {l m out n c} (h : Inserted l m out n c) (unit : n=1) :
    clauseAt l out c = [SATModel.literal (get l out .scratch 0)] := by
  subst n; rw [h.newClause,h.scratch 0 (by decide)]; rfl

theorem Inserted.unit_holds {l m out n c} (h : Inserted l m out n c) (unit : n=1)
    (a : RupCheck.Assignment) (models : ActiveDB.Models l out a) : RupCheck.Holds a (SATModel.literal (get l out .scratch 0)) := by
  have holds := models c (by rw [h.count]; omega)
  rw [h.unitClause unit] at holds
  obtain ⟨lit,member,trueLit⟩ := holds
  exact List.mem_singleton.mp member ▸ trueLit

/-- Equality of clauses here is equality of lists of literals, preserving
order and multiplicity. Installing watches after publication preserves their
contents, so the physical result decodes identically even for wide rows. -/
theorem Appended.inserted {l m a out c u n} (h : Appended l m a c u n)
    (lay : ActiveDB.Layout l a) (db : ActiveDB.RepresentedDB l a) (packed : PackedTo l m u.toNat)
    (f : WatchRebuild.Frame l a out) (assign : ∀ v, v < l.vars.toNat → get l out .assign v = get l m .assign v)
    (seen : ∀ v, v < l.vars.toNat → get l out .seen v = get l m .seen v)
    (scratch : ∀ i, i < n.toNat → get l out .scratch i=get l m .scratch i) : Inserted l m out n c := by
  have hdr := f.headers lay db
  have oldStore (j : Nat) (hj : j<l.store_cap.toNat) : get l out .store j = get l a .store j :=
    f.read _ (.inl (by have limit := lay.regions.store; change l.store_at.toNat+j < _; omega))
  refine ⟨h.oldCount,hdr.count_eq.trans h.count,?_,?_,assign,seen,scratch⟩
  · intro d live
    have small := h.oldCount ▸ live
    have here : d.toNat<ActiveDB.count l a := by rw [h.count]; omega
    change (SATModel.rawClause out (l.store_at.toNat+ActiveDB.start l out d) (ActiveDB.width l out d)).map _ = _
    rw [hdr.starts d here,hdr.widths d here,h.starts d small,h.widths d small]
    apply congrArg (List.map SATModel.literal)
    unfold SATModel.rawClause
    apply List.map_congr_left; intro i member
    have inside := List.mem_range.mp member
    change i < ActiveDB.width l m d at inside
    have lim := packed d live
    have span := db.store d here
    rw [h.starts d small,h.widths d small] at span
    simpa only [get,addr,base,Nat.add_assoc] using
      (oldStore (ActiveDB.start l m d+i) (by omega)).trans (h.oldWords _ (by omega))
  · have here : c.toNat<ActiveDB.count l a := by rw [h.count]; omega
    change (SATModel.rawClause out (l.store_at.toNat+ActiveDB.start l out c) (ActiveDB.width l out c)).map _ = _
    rw [hdr.starts c here,hdr.widths c here,h.newStart,h.newWidth]
    apply congrArg (List.map SATModel.literal)
    unfold SATModel.rawClause
    apply List.map_congr_left; intro i member
    have span := db.store c here
    rw [h.newStart,h.newWidth] at span
    have inside := List.mem_range.mp member
    simpa only [get,addr,base,Nat.add_assoc] using (oldStore (u.toNat+i) (by omega)).trans (h.newWords i inside)

end Oak.SATPropagation.WatchLoad
