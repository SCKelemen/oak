import Oak.SATSignedFixture
import Oak.SATWatchInstallLists
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.WatchSearch.Relocation
open Oak.SATPropagation.WatchInstallLists

namespace WatchInstallChecks

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 3, clause_cap := 2, store_cap := 4, level_at := 4, reason_at := 8, trail_at := 12,
    starts_at := 16, lengths_at := 18, store_at := 20, watch_head_at := 24, watch_next_at := 32,
    watch_block_at := 36, learnt_at := 40, literal_state_at := 40, remap_at := 46, state_at := 48 }

-- Row 0 watches words 4 and 2. Row 1 watches word 2 at both slots.
private def initial : Array UInt32 :=
  SignedLookup.reserve l (#[0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,2, 2,2, 4,2,2,2,
    SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,
    99,99,99,99, 99,99,99,99, 0,0, 2])

private theorem layout : ActiveDB.Layout l initial := by
  constructor
  · refine ⟨?_,by decide,by decide,by decide,?_⟩ <;> constructor <;> decide +kernel
  all_goals decide +kernel

private def m₁ := (((initial.setIfInBounds 46 2).setIfInBounds 32 SAT_NONE).setIfInBounds 28 0).setIfInBounds 36 2
private def m₂ := ((m₁.setIfInBounds 33 SAT_NONE).setIfInBounds 26 1).setIfInBounds 37 4
private def m₃ := (((m₂.setIfInBounds 47 2).setIfInBounds 34 1).setIfInBounds 26 2).setIfInBounds 38 2
private def m₄ := ((m₃.setIfInBounds 35 2).setIfInBounds 26 3).setIfInBounds 39 2
private theorem call₁ : sat_watch l initial 0 0 1 = some ((),m₁) := by decide +kernel
private theorem call₂ : sat_watch l m₁ 0 1 1 = some ((),m₂) := by decide +kernel
private theorem call₃ : sat_watch l m₂ 1 0 1 = some ((),m₃) := by decide +kernel
private theorem call₄ : sat_watch l m₃ 1 1 1 = some ((),m₄) := by decide +kernel

private theorem row {c : UInt32} (live : c.toNat < 2) : c = 0 ∨ c = 1 := by
  have h : c.toNat = 0 ∨ c.toNat = 1 := by omega
  exact h.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp

private theorem db {m : Array UInt32} (count : ActiveDB.count l m = 2)
    (rows : ∀ i : Fin 2, ActiveDB.start l m i.val.toUInt32 = 2*i ∧ ActiveDB.width l m i.val.toUInt32 = 2) :
    ActiveDB.RepresentedDB l m := by
  have h₀ := rows 0; have h₁ := rows 1
  change ActiveDB.start l m 0 = 0 ∧ ActiveDB.width l m 0 = 2 at h₀
  change ActiveDB.start l m 1 = 2 ∧ ActiveDB.width l m 1 = 2 at h₁
  refine ⟨by rw [count]; decide,?_,?_⟩
  · intro i hi; rw [count] at hi; rcases row hi with rfl | rfl <;> simp only [h₀.1,h₀.2,h₁.1,h₁.2] <;> decide
  · intro i j hi hj ne; rw [count] at hi hj
    rcases row hi with rfl | rfl <;> rcases row hj with rfl | rfl <;> simp_all

private theorem empty : State l initial (fun _ => False) (fun _ => []) := by
  apply State.empty
  intro f valid
  have h : f.toNat < 8 := valid
  have all : ∀ i : Fin 8, (Pointer.head i.val.toUInt32).read l initial = SAT_NONE := by decide +kernel
  exact (show f.toNat.toUInt32 = f from UInt32.ofNat_toNat).symm ▸ all ⟨_,h⟩

private def with0 := push (push (fun _ => []) 4 0) 2 1
private def with1 := push (push with0 2 2) 2 3

private theorem complete : State l m₄ (fun n => n = 3 ∨ n = 2 ∨ n = 1 ∨ n = 0 ∨ False) with1 := by
  have first := empty.installPair layout (db rfl (by decide +kernel)) (by decide) (by decide)
    (by unfold Pointer.valid; decide) (by unfold Pointer.valid; decide) (by decide) (by decide) call₁ call₂
  have next := first.installPair (layout.of_size (by decide +kernel)) (db rfl (by decide +kernel)) (by decide) (by decide)
    (by unfold Pointer.valid; decide) (by unfold Pointer.valid; decide) (by decide) (by decide) call₃ call₄
  exact next

-- Identical watched words prepend two distinct node IDs to the pre-existing
-- list. The other nonempty list is unchanged.
example : Represents l m₄ 2 [3,2,1] ∧ Represents l m₄ 4 [0] :=
  ⟨complete.physical 2 (by unfold Pointer.valid; decide),complete.physical 4 (by unfold Pointer.valid; decide)⟩

-- Inserting an already linked node sets its next to itself; freshness is
-- necessary to exclude this actual self-loop.
private def repeated := m₄.setIfInBounds 35 3
example : sat_watch l m₄ 1 1 1 = some ((),repeated) ∧
    (Pointer.link 3).read l repeated = 3 ∧ ¬Represents l repeated 2 [3,2,1] := by
  simp only [Represents,Chain,Pointer.read,Pointer.addr,Pointer.valid]; decide +kernel

run_cmd do
  for n in [``State.empty,``State.congr,``State.frame,``watched_encoded,``pointers,``State.install,``State.installPair] do
    for axiomName in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{n} depends on nonstandard axiom {axiomName}"

end WatchInstallChecks
