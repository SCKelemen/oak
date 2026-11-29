import Oak.Utf8Blocks
import Oak.Stdlib.Utf8RestartLaws

/-!
# Error positions from the UTF-8 vector scan

`utf8.locate` checks the same steps as `utf8.valid`, stopping as soon as
a step has an error lane. At the padded tail it also checks the incomplete
mask. A failing step restarts the extracted scalar locator up to three
bytes before the step. This model uses the block operations of
`Oak.Utf8Blocks` and the scalar implementation of `locate_from`.
-/
namespace Oak.Utf8Locate

open Oak.Utf8Blocks Oak.Utf8Flat
open Oak.Stdlib.Utf8 (vectorBytes utf8_pkg_locate_from utf8_pkg_first_error)

private def groupStep (bs : List (BitVec 8)) (b : Nat) (s : St) : St :=
  step64 s (blockOf bs b) (blockOf bs (b + 1)) (blockOf bs (b + 2)) (blockOf bs (b + 3))

private def blockStep (bs : List (BitVec 8)) (b : Nat) (s : St) : St := step s (blockOf bs b)

/-- All earlier steps passed, so testing the accumulated error after this
step tests precisely its newly raised lanes. Return the byte offset of the
first failing step or carry the final state to the next loop. -/
private def visit (next : Nat → St → St) (stride : Nat) : Nat → Nat → St → Sum Nat St
  | 0, _, s => .inr s
  | count + 1, b, s =>
    let t := next b s
    if vany t.error then .inl (16 * b) else visit next stride count (b + stride) t

/-- The two early-exit loops and the final padded block. A successful
scan returns `none`. A rejected block returns its starting byte offset. -/
def failingStep (bs : List (BitVec 8)) : Option Nat :=
  let groups := bs.length / 64
  let blocks := bs.length / 16
  match visit (groupStep bs) 4 groups 0 init with
  | .inl off => some off
  | .inr s =>
    match visit (blockStep bs) 1 (blocks - 4 * groups) (4 * groups) s with
    | .inl off => some off
    | .inr t =>
      let last := blockStep bs blocks t
      if vany (vor last.error last.incomplete) then some (16 * blocks) else none

private def Clean (bs : List (BitVec 8)) (b : Nat) (s : St) : Prop :=
  Inv s ∧ Equiv s (ref bs b) ∧ vany s.error = false

private def CanRestart (bs : List (BitVec 8)) (off : Nat) : Prop :=
  off ≤ bs.length ∧ ∀ k < off, flatError bs k = 0

private theorem invalid_of_error {bs : List (BitVec 8)} {b : Nat} {s : St}
    (eq : Equiv s (ref bs b)) (bad : vany s.error = true) :
    ¬Oak.Utf8Validity.Valid (bs.map BitVec.toNat) := by
  intro valid
  obtain ⟨j, _, block⟩ := (ref_spec bs b).2.2.mp (eq.1.mp bad)
  obtain ⟨i, hi, raised⟩ := (vany_iff _).mp block
  rw [checkBlock_lane bs j i hi] at raised
  exact raised ((flat_valid bs).mpr valid _)

private theorem clean_prefix {bs : List (BitVec 8)} {b : Nat} {s : St} (clean : Clean bs b s)
    (bound : 16 * b ≤ bs.length) : CanRestart bs (16 * b) := by
  refine ⟨bound, fun k hk => ?_⟩
  apply Decidable.byContradiction
  intro bad
  have block := (vany_iff (checkBlock (prevBlockOf bs (k / 16)) (blockOf bs (k / 16)))).mpr ⟨k % 16, by omega, by
    rw [checkBlock_lane bs (k / 16) (k % 16) (by omega)]
    simpa only [Nat.div_add_mod] using bad⟩
  have raised := (ref_spec bs b).2.2.mpr ⟨k / 16, by omega, block⟩
  have := clean.2.1.1.mpr raised
  simp [clean.2.2] at this

private theorem group_preserves (bs : List (BitVec 8)) (b : Nat) (s : St) (clean : Clean bs b s) :
    Inv (groupStep bs b s) ∧ Equiv (groupStep bs b s) (ref bs (b + 4)) := by
  simpa [runSteps, groupStep] using runSteps_equiv bs 1 s b clean.1 clean.2.1

private theorem block_preserves (bs : List (BitVec 8)) (b : Nat) (s : St) (clean : Clean bs b s) :
    Inv (blockStep bs b s) ∧ Equiv (blockStep bs b s) (ref bs (b + 1)) := by
  simpa [runBlocks, blockStep] using runBlocks_equiv bs 1 s b clean.1 clean.2.1

private theorem visit_spec (bs : List (BitVec 8)) (next : Nat → St → St) (stride : Nat)
    (preserves : ∀ b s, Clean bs b s → Inv (next b s) ∧ Equiv (next b s) (ref bs (b + stride)))
    (count b : Nat) (s : St) (clean : Clean bs b s) (fits : 16 * (b + stride * count) ≤ bs.length) :
    match visit next stride count b s with
    | .inl off => CanRestart bs off ∧ ¬Oak.Utf8Validity.Valid (bs.map BitVec.toNat)
    | .inr t => Clean bs (b + stride * count) t := by
  induction count generalizing b s with
  | zero => simpa [visit] using clean
  | succ n ih =>
    rw [Nat.mul_succ, show b + (stride * n + stride) = (b + stride) + stride * n by omega] at fits ⊢
    by_cases bad : vany (next b s).error = true
    · simp only [visit, if_pos bad]
      exact ⟨clean_prefix clean (by omega), invalid_of_error (preserves b s clean).2 bad⟩
    · simp only [visit, if_neg bad]
      have h := preserves b s clean
      exact ih (b + stride) (next b s) ⟨h.1, h.2, by simpa using bad⟩ fits

/-- A rejected stream has a clean prefix up to the first failing step.
Valid input completes the vector scan without calling the scalar locator. -/
theorem failingStep_spec (bs : List (BitVec 8)) :
    match failingStep bs with
    | some off => (off ≤ bs.length ∧ ∀ k < off, flatError bs k = 0) ∧
        ¬Oak.Utf8Validity.Valid (bs.map BitVec.toNat)
    | none => Oak.Utf8Validity.Valid (bs.map BitVec.toNat) := by
  let g := bs.length / 64
  let b := bs.length / 16
  have splitAt : 4 * g + (b - 4 * g) = b := by dsimp [b, g]; omega
  have clean : Clean bs 0 init := ⟨inv_init, Equiv.refl _, by decide⟩
  have big := visit_spec bs _ 4 (group_preserves bs) g 0 init clean (by dsimp [g]; omega)
  dsimp only [failingStep]
  cases h : visit (groupStep bs) 4 g 0 init with
  | inl off =>
    rw [h] at big
    exact big
  | inr s =>
    rw [h] at big
    dsimp only
    have small := visit_spec bs _ 1 (block_preserves bs) (b - 4 * g) (4 * g) s
      (by simpa using big) (by simp only [Nat.one_mul, splitAt]; dsimp [b]; omega)
    cases h' : visit (blockStep bs) 1 (b - 4 * g) (4 * g) s with
    | inl off =>
      rw [h'] at small
      exact small
    | inr t =>
      rw [h'] at small
      dsimp only
      simp only [Nat.one_mul, splitAt] at small
      have eq := (block_preserves bs b t small).2
      have verdictEq := (verdict_of_equiv eq).trans (verdict_of_equiv (program_equiv bs)).symm
      by_cases bad : vany (vor (blockStep bs b t).error (blockStep bs b t).incomplete) = true
      · have ok := clean_prefix small (by dsimp [b]; omega)
        rw [if_pos bad]
        exact ⟨ok, fun valid => (verdictEq.mpr ((program_valid bs).mpr valid)) bad⟩
      · have valid := (program_valid bs).mp (verdictEq.mp bad)
        rw [if_neg bad]
        exact valid

theorem no_restart_iff_valid (bs : List (BitVec 8)) :
    failingStep bs = none ↔ Oak.Utf8Validity.Valid (bs.map BitVec.toNat) := by
  have spec := failingStep_spec bs
  cases h : failingStep bs with
  | none => simpa [h] using spec
  | some off =>
    rw [h] at spec
    simp [spec.2]

/-- Error offset returned by the block model and the extracted scalar fallback. -/
def locate (src : Array UInt8) (fuel : Nat) : Option UInt32 :=
  match failingStep (vectorBytes src) with
  | none => some src.size.toUInt32
  | some off => utf8_pkg_locate_from src off.toUInt32 fuel

/-- Every error offset from the vector locator agrees with the extracted
scalar locator, including success at the end of a valid view. -/
theorem locate_eq_first_error (src : Array UInt8) (fuel : Nat) (sizeFits : src.size < 2 ^ 32)
    (enough : src.size + 1 < fuel) : locate src fuel = utf8_pkg_first_error src fuel := by
  have spec := failingStep_spec (vectorBytes src)
  cases h : failingStep (vectorBytes src) with
  | some off =>
    rw [h] at spec
    have bound : off ≤ src.size := by simpa [vectorBytes] using spec.1.1
    have exactOff : off.toUInt32.toNat = off := Nat.mod_eq_of_lt (by omega)
    simp only [locate, h]
    exact Oak.Stdlib.Utf8.locate_from_spec src off.toUInt32 fuel sizeFits enough (by omega) (by simpa [exactOff] using spec.1.2)
  | none =>
    rw [h] at spec
    obtain ⟨r, ran, _, valid⟩ := Oak.Stdlib.Utf8.first_error_spec src fuel sizeFits enough
    rw [valid.mpr (by simpa [vectorBytes, List.map_map, Function.comp_def] using spec)] at ran
    simpa [locate, h] using ran.symm

end Oak.Utf8Locate
