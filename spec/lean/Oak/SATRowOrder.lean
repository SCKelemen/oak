import Oak.SATWatchLoadState

/-! In increasing clause ID order, allocated literal spans end before the next
row starts. Empty rows may share their start with another row. -/
namespace Oak.SATPropagation.ActiveDB

def Ordered (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ c d : UInt32, c.toNat < d.toNat → d.toNat < count l m → start l m c + width l m c ≤ start l m d

theorem Ordered.headers {l m out} (old : Ordered l m) (h : Headers l m out) : Ordered l out := by
  intro c d before live
  rw [h.count_eq] at live
  have hc := Nat.lt_trans before live
  rw [h.starts c hc,h.widths c hc,h.starts d live]; exact old c d before live

/-- Convert actual UInt32 IDs into the consecutive natural-index test of the
in-place compactor. The active clause count is itself a stored UInt32. -/
theorem Ordered.adjacent {l m} (ordered : Ordered l m) (i : Nat) (live : i+1 < count l m) :
    Compaction.start l m i + Compaction.width l m i ≤ Compaction.start l m (i+1) := by
  have top : count l m < 2^32 := (Queue.word l m ST_CLAUSES).toNat_lt
  have a : (UInt32.ofNat i).toNat=i := Nat.mod_eq_of_lt (by omega)
  have b : (UInt32.ofNat (i+1)).toNat=i+1 := Nat.mod_eq_of_lt (by omega)
  have h := ordered (UInt32.ofNat i) (UInt32.ofNat (i+1)) (by rw [a,b]; omega) (by rw [b]; exact live)
  change Compaction.start l m (UInt32.ofNat i).toNat + Compaction.width l m (UInt32.ofNat i).toNat ≤
    Compaction.start l m (UInt32.ofNat (i+1)).toNat at h
  rwa [a,b] at h

theorem Step.headers {l m out} (step : Step l m out) (lay : Layout l m) (db : RepresentedDB l m) :
    Headers l m out := by
  cases step with
  | replacement node live ran => exact (ActiveDB.replacement node lay db live ran).1
  | unit _ _ _ _ ready ran => exact (enqueue_frame lay db ready ran).1

theorem Steps.headers {l m out} (steps : Steps l m out) (lay : Layout l m) (db : RepresentedDB l m) :
    Headers l m out := by
  induction steps with
  | nil => exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | snoc prev step ih =>
    obtain ⟨valid,rows,_⟩ := prev.preserves lay db
    have h := step.headers valid rows
    exact ⟨h.count_eq.trans ih.count_eq,fun c hc => (h.starts c (ih.count_eq ▸ hc)).trans (ih.starts c hc),
      fun c hc => (h.widths c (ih.count_eq ▸ hc)).trans (ih.widths c hc)⟩

end Oak.SATPropagation.ActiveDB

namespace Oak.SATPropagation.WatchLoad

/-- A new descriptor starts at the old bump cursor. Old spans were already
ordered and each ends at or below that cursor. This includes zero-width rows. -/
theorem Appended.ordered {l m a c u n} (h : Appended l m a c u n) (before : ActiveDB.Ordered l m)
    (packed : PackedTo l m u.toNat) : ActiveDB.Ordered l a := by
  intro i j lt live
  rw [h.count] at live
  have small : i.toNat<c.toNat := by omega
  rw [h.starts i small,h.widths i small]
  by_cases eq : j=c
  · subst j; rw [h.newStart]; exact packed i (h.oldCount ▸ small)
  · have old : j.toNat<c.toNat := by
      have ne : j.toNat≠c.toNat := fun same => eq (UInt32.toNat_inj.mp same)
      omega
    rw [h.starts j old]; exact before _ _ lt (h.oldCount ▸ old)

end Oak.SATPropagation.WatchLoad
