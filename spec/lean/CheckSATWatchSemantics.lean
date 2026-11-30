import Oak.SATSignedFixture
import Oak.SATWatchSemantics
import Lean

set_option maxRecDepth 2048

open Oak Oak.SATPropagation Oak.SATPropagation.WatchSearch Oak.SATPropagation.WatchVisit
open Oak.SATPropagation.WatchVisit.Semantics

namespace Checks

private def arena : SatLayout :=
  { (default : SatLayout) with
    vars := 6, clause_cap := 1, store_cap := 4, level_at := 8, reason_at := 16, trail_at := 24,
    starts_at := 32, lengths_at := 33, store_at := 34, watch_head_at := 38, watch_next_at := 54,
    watch_block_at := 56, literal_state_at := 58, remap_at := 70, state_at := 72 }

/-- The clause is [¬x0, x2, x1, x3]. The circular search begins at the last
slot. Unrelated x4 is eliminated, and x5 carries a noncanonical code. -/
private def input (other : UInt32) : Array UInt32 :=
  SignedLookup.reserve arena (#[2, 1, other, 1, 3, 9, 0, 0,                  -- assignments
    0, 0, 0, 0, 0, 0, 0, 0,                      -- levels
    0, 0, SAT_NONE, 0, 0, 0, 0, 0,               -- reasons
    0, 0, 0, 0, 0, 0, 0, 0,                      -- trail
    0, 4, 0, 5, 3, 7,                            -- start, width, clause literals
    0, SAT_NONE, SAT_NONE, SAT_NONE, SAT_NONE, 1, SAT_NONE, SAT_NONE,
    SAT_NONE, SAT_NONE, SAT_NONE, SAT_NONE, SAT_NONE, SAT_NONE, SAT_NONE, SAT_NONE,
    SAT_NONE, SAT_NONE, 5, 0, 3, 0,              -- next, blockers, cursor, padding
    0, 0, 0, 0, 0, 4, 0, 0, 0, 0])               -- state

private def watch (other : UInt32) : Watch :=
  { clause := 0, slot := 0, next := SAT_NONE, other := 5, value := other, start := 0, width := 4, cursor := 3 }

private theorem four {p : UInt32 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3)
    (i : UInt32) (inside : i < 4) : p i := by
  have bound : i.toNat < 4 := UInt32.lt_iff_toNat_lt.mp inside
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 := by omega
  rcases this with h | h | h | h
  · exact (show i = 0 from UInt32.toNat_inj.mp h) ▸ h0
  · exact (show i = 1 from UInt32.toNat_inj.mp h) ▸ h1
  · exact (show i = 2 from UInt32.toNat_inj.mp h) ▸ h2
  · exact (show i = 3 from UInt32.toNat_inj.mp h) ▸ h3

private theorem physical (other : UInt32) (h : other = 0 ∨ other = 1) : Physical arena (input other) 0 true := by
  rcases h with rfl | rfl <;> constructor <;> first | decide +kernel | (intros; unfold Fits; decide +kernel)

private theorem depicted (other : UInt32) (h : other = 0 ∨ other = 1) : Represented arena (input other) (watch other) 0 := by
  rcases h with rfl | rfl <;> constructor <;> first | exact SignedLookup.of_checks (by decide +kernel) | decide +kernel | apply four <;> decide +kernel

private theorem exhausted (other : UInt32) (h : other = 0 ∨ other = 1) : Exhausted arena (input other) (watch other) := by
  constructor
  · right; change 2 ≤ (3 : UInt32) ∧ (3 : UInt32) < 4; decide
  · intro i lower upper
    apply four (p := fun i => 2 ≤ i → available arena (input other) 0 i = false) _ _ _ _ i upper lower
    · intro h; exact False.elim ((by decide : ¬(2 : UInt32) ≤ 0) h)
    · intro h; exact False.elim ((by decide : ¬(2 : UInt32) ≤ 1) h)
    · intro _; rcases h with rfl | rfl <;> decide +kernel
    · intro _; rcases h with rfl | rfl <;> decide +kernel

private def afterUnit : Array UInt32 := Id.run do
  let m := (((input 0).setIfInBounds 2 2).setIfInBounds 10 4).setIfInBounds 18 0
  return SignedLookup.fixture arena ((m.setIfInBounds 24 5).setIfInBounds 75 1)

example : sat_propagate.loop2 arena (input 0) SAT_NONE 5 2 true 0 SAT_NONE 0 5 =
    some (afterUnit, SAT_NONE, 6, 2, 0, SAT_NONE) := by decide +kernel

example : sat_propagate.loop2 arena (input 1) SAT_NONE 5 2 true 0 SAT_NONE 0 5 =
    some (input 1, 0, 6, 2, 0, SAT_NONE) := by decide +kernel

example : ∃ out, SATEnqueue.Enqueued arena (input 0) out 5 0 ∧
    (∀ a, Extends arena out a ↔ Extends arena (input 0) a ∧ RupCheck.SatisfiesClause a (clauseAt arena (input 0) 0)) ∧
    sat_propagate.loop2 arena (input 0) SAT_NONE 5 2 true 0 SAT_NONE 0 5 =
      sat_propagate.loop2 arena out SAT_NONE 6 2 true 0 0 SAT_NONE 4 :=
  (unit_sound 5 2 SAT_NONE 4 (by decide) (physical 0 (Or.inl rfl)) (by rfl) (depicted 0 (Or.inl rfl)) (exhausted 0 (Or.inl rfl))
    (by constructor <;> decide +kernel) (by decide) rfl (by constructor <;> decide +kernel)).2

example (a : RupCheck.Assignment) (ext : Extends arena (input 1) a) :
    ¬ RupCheck.SatisfiesClause a (clauseAt arena (input 1) 0) :=
  (conflict_sound 5 2 SAT_NONE 4 (by decide) (physical 1 (Or.inr rfl)) (by rfl) (depicted 1 (Or.inr rfl)) (exhausted 1 (Or.inr rfl))
    (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)).1 a ext

-- Both Boolean values for the free and unrelated variables extend the same input.
private def completion (x2 x4 x5 : Bool) : RupCheck.Assignment := fun v =>
  if v = 0 then true else if v = 2 then x2 else if v = 4 then x4 else if v = 5 then x5 else false

example (x2 x4 x5 : Bool) : Extends arena (input 0) (completion x2 x4 x5) := by
  intro v hv
  change v < 6 at hv
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert +kernel

-- The same non-Boolean codes in the visited clause violate its local admission premise.
example : ¬ Represented arena (input 3) (watch 3) 0 := fun h => by
  have impossible := (h.active 1 (by decide)).2
  exact (by decide +kernel : ¬ (value arena (input 3) 2).toNat ≤ 2) impossible

example : ¬ Represented arena (input 9) (watch 9) 0 := fun h => by
  have impossible := (h.active 1 (by decide)).2
  exact (by decide +kernel : ¬ (value arena (input 9) 2).toNat ≤ 2) impossible

-- The four-literal clause has three earlier falsified antecedents, deliberately
-- placed in a different order on the trail from their order in the clause.
private def chronological : Array UInt32 :=
  ((((input 0).setIfInBounds 24 6).setIfInBounds 25 1).setIfInBounds 26 2).setIfInBounds 75 3

private def chronologicalOut : Array UInt32 := Id.run do
  let m := ((chronological.setIfInBounds 2 2).setIfInBounds 10 4).setIfInBounds 18 0
  return SignedLookup.fixture arena ((m.setIfInBounds 27 5).setIfInBounds 75 4)

example : TrailCovers arena chronological := by
  intro v hv live
  change v < 6 at hv
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide +kernel, by decide +kernel⟩
  · exact ⟨2, by decide +kernel, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (value arena chronological 2 = 1 ∨ value arena chronological 2 = 2)) live)
  · exact ⟨0, by decide +kernel, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (value arena chronological 4 = 1 ∨ value arena chronological 4 = 2)) live)
  · exact False.elim ((by decide +kernel : ¬ (value arena chronological 5 = 1 ∨ value arena chronological 5 = 2)) live)

example : sat_propagate.loop2 arena chronological SAT_NONE 5 2 true 0 SAT_NONE 0 5 =
    some (chronologicalOut, SAT_NONE, 6, 2, 0, SAT_NONE) := by decide +kernel
example : (SATEnqueue.trail arena chronologicalOut).map SATModel.literal =
    [RupCheck.negate (SATModel.literal 7), RupCheck.negate (SATModel.literal 0),
     RupCheck.negate (SATModel.literal 3), SATModel.literal 5] := by decide +kernel
example : ¬ TrailCovers arena (input 0) := by
  intro covered
  obtain ⟨i, hi, _⟩ := covered 0 (by decide) (Or.inr (by decide +kernel))
  exact Nat.not_lt_zero i hi

end Checks

run_cmd do
  for name in [``extension_exists, ``watch_words, ``slot_present, ``mem_clauseAt, ``opposite_false, ``other_slots_false, ``TrailCovers.enqueue, ``unit_reason_order, ``unit_chronological, ``clause_iff_other, ``enqueue_extends, ``unit_sound, ``conflict_sound] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
