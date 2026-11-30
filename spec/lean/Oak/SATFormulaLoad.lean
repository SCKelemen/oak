import Oak.SATBacktrackHeap
import Oak.SATWatchRead

/-! The accepted framed-clause loop. Each successful iteration consumes the
length word and its literals and applies the reader, insertion and unit actions
in their source order. -/
namespace Oak.SATPropagation.FormulaLoad

abbrev setState (l : SatLayout) (m : Array UInt32) (k x : UInt32) :=
  m.setIfInBounds (l.state_at+k).toNat x

def unitAction (l : SatLayout) (m : Array UInt32) (added : UInt32) (fuel : Nat) : Option (Array UInt32) := do
  let lit := m.getD l.learnt_at.toNat 0
  let a := m.getD (l.assign_at + lit / 2).toNat 0
  if a == 0 then
    let (_,out) ← sat_enqueue l m lit added fuel
    pure out
  else if a == 1+(lit &&& 1) then pure m
  else pure (setState l m ST_PENDING added)

/-- The action following the reader, in the order used by the loader. -/
def classify (l : SatLayout) (a : Array UInt32) (k c : UInt32) (fuel : Nat) : Option (Array UInt32 × Bool) := do
  if k != SAT_NONE then
    let b ← if decide (k > 3) then pure (setState l a ST_WIDE_INPUT 1) else pure a
    let (added,next) ← sat_add_learnt l b k (c+1) fuel
    let ok := added != SAT_NONE
    let noEmpty ← if k == 0 && ok then pure (setState l next ST_STATUS SAT_UNSATISFIABLE) else pure next
    let out ← if k == 1 && ok then unitAction l noEmpty added fuel else pure noEmpty
    pure (out,ok)
  else pure (a, a.getD (l.state_at+ST_STATUS).toNat 0 != SAT_MALFORMED)

def consume (l : SatLayout) (m words : Array UInt32) (at_ n c : UInt32) (fuel : Nat) :
    Option (Array UInt32 × Bool) := do
  let (k,a) ← sat_read_clause l m words (at_+1) n fuel
  classify l a k c fuel

private theorem bind_if (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :
    (if p then a else b).bind f = if p then a.bind f else b.bind f := by split <;> rfl

theorem loop_step (l : SatLayout) (m words : Array UInt32) (ok : Bool) (total at_ end_ c : UInt32) (fuel : Nat) :
    sat_load_formula_pass.loop8 l m words ok total at_ end_ c (fuel+1) =
      if c < total ∧ ok = true then
        let n := words.getD at_.toNat 0
        if at_ < end_ ∧ n ≤ end_ - at_ - 1 then do
          let (out,next) ← consume l m words at_ n c fuel
          sat_load_formula_pass.loop8 l out words next total (at_+1+n) end_ (c+1) fuel
        else sat_load_formula_pass.loop8 l m words false total at_ end_ (c+1) fuel
      else some (m,ok,at_,c) := by
  by_cases enter : c < total ∧ ok = true
  · have test : (decide (c < total) && ok) = true := by simp [enter.1,enter.2]
    rw [sat_load_formula_pass.loop8,if_pos test,if_pos enter]
    by_cases inside : at_ < end_
    · simp only [inside,decide_true,if_true,Bool.true_and,true_and]
      by_cases fits : words.getD at_.toNat 0 ≤ end_-at_-1
      · simp only [fits,decide_true,if_true,consume]
        cases rd : sat_read_clause l m words (at_+1) (words.getD at_.toNat 0) fuel with
        | none => rfl
        | some pair =>
          obtain ⟨k,a⟩ := pair
          simp only [sat_state,sat_set,sat_lit_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
          simp only [classify,unitAction,setState,Option.bind_eq_bind,Option.pure_def,Option.bind_assoc,bind_if,Option.bind_some]
      · simp only [fits,decide_false,Bool.false_eq_true,if_false]; rfl
    · simp only [inside,decide_false,Bool.false_eq_true,if_false,Bool.false_and,false_and]; rfl
  · have inactive : (decide (c < total) && ok) = false := by cases ok <;> simp_all
    rw [sat_load_formula_pass.loop8,if_neg (by simp [inactive]),if_neg enter]; rfl

/-- Induction over exactly the rows in an accepted execution. The machine
word cursor advances without wrap, so each length and payload lies inside
the input bound and the final clause index is exactly the declared count. -/
theorem accepted {l m words ok total at_ end_ c fuel out last count}
    (run : sat_load_formula_pass.loop8 l m words ok total at_ end_ c fuel = some (out,true,last,count))
    (index : c ≤ total) (P : Array UInt32 → UInt32 → UInt32 → Prop) (first : P m at_ c)
    (step : ∀ a pos id f b, P a pos id → id < total → pos < end_ →
      let n := words.getD pos.toNat 0
      pos.toNat+1+n.toNat ≤ end_.toNat →
      consume l a words pos n id f = some (b,true) → P b (pos+1+n) (id+1)) :
    ok = true ∧ count = total ∧ P out last count := by
  induction fuel generalizing m ok at_ c with
  | zero => simp [sat_load_formula_pass.loop8] at run
  | succ f ih =>
    rw [loop_step] at run
    split at run
    · rename_i active
      dsimp only at run
      split at run
      · rename_i bounds
        cases walked : consume l m words at_ (words.getD at_.toNat 0) c f with
        | none => rw [walked] at run; contradiction
        | some z =>
          obtain ⟨b,success⟩ := z
          simp only [walked] at run
          have inc : (c+1).toNat = c.toNat+1 := Backtrack.addAddr _ _ (by
            have hi := UInt32.lt_iff_toNat_lt.mp active.1; have := total.toNat_lt
            change c.toNat+1 < 2^32; omega)
          have index' : c+1 ≤ total := UInt32.le_iff_toNat_le.mpr (by rw [inc]; exact UInt32.lt_iff_toNat_lt.mp active.1)
          have ok' : success = true := by
            cases success with
            | true => rfl
            | false =>
              cases f with
              | zero => simp [sat_load_formula_pass.loop8] at run
              | succ f => simp [loop_step] at run
          subst success
          have poslt := UInt32.lt_iff_toNat_lt.mp bounds.1
          have diff : (end_-at_).toNat = end_.toNat-at_.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt bounds.1)
          have left : (1 : UInt32) ≤ end_-at_ := UInt32.le_iff_toNat_le.mpr (by rw [diff]; change 1 ≤ _; omega)
          have size := UInt32.le_iff_toNat_le.mp bounds.2
          rw [UInt32.toNat_sub_of_le _ _ left,diff] at size
          have next := step m at_ c f b first active.1 bounds.1 (by change _ ≤ _-1 at size; omega) walked
          exact ⟨active.2,(ih run index' next).2⟩
      · cases f with
        | zero => simp [sat_load_formula_pass.loop8] at run
        | succ f => simp [loop_step] at run
    · rename_i stopped
      simp only [Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run
      have eq : c = total := UInt32.le_antisymm index (UInt32.not_lt.mp (by simpa using stopped))
      exact ⟨rfl,eq,first⟩

end Oak.SATPropagation.FormulaLoad
