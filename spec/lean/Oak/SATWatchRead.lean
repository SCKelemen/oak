import Oak.SATWatchLoad

/-! The literal-range check and retained scratch words of the real framed
clause reader. -/
namespace Oak.SATPropagation.WatchLoad

def inputWord (words : Array UInt32) (at_ i : UInt32) := words.getD (at_+i).toNat 0
def ValidInput (l : SatLayout) (words : Array UInt32) (at_ n : UInt32) : Prop :=
  ∀ i : UInt32, i<n → inputWord words at_ i / 2 < l.vars

private theorem invalid_loop (l m words at_ n k taut j) (fuel : Nat) :
    sat_read_clause.loop1 l m words at_ n k taut false j fuel =
      if fuel=0 then none else some (m,k,taut,false,j) := by cases fuel <;> simp [sat_read_clause.loop1]

private theorem input_loop {l m words at_ n k taut valid j out count t stop} (fuel : Nat)
    (prefixOk : ValidInput l words at_ j)
    (run : sat_read_clause.loop1 l m words at_ n k taut valid j fuel = some (out,count,t,true,stop)) :
    ValidInput l words at_ n := by
  induction fuel generalizing m k taut valid j with
  | zero => simp [sat_read_clause.loop1] at run
  | succ f ih =>
    cases valid with
    | false => simp [sat_read_clause.loop1] at run
    | true =>
      by_cases more : j<n
      · let lit := inputWord words at_ j
        let w := lit/2
        let mark := (1 : UInt32)+lit%2
        let prior := m.getD (l.seen_at+w).toNat 0
        simp only [sat_read_clause.loop1,more,decide_true,Bool.and_self,if_true] at run
        change (do let (a,k',t') ← (if decide (w<l.vars) && !taut then _ else _ :
            Option (Array UInt32 × UInt32 × Bool)); sat_read_clause.loop1 l a words at_ n k' t' (decide (w<l.vars)) (j+1) f) = _ at run
        by_cases good : w<l.vars
        · have pref : ValidInput l words at_ (j+1) := by
            intro i hi
            by_cases old : i<j
            · exact prefixOk i old
            · have jlt : j.toNat<n.toNat := more
              have hi' : i.toNat<(j+1).toNat := hi
              rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by have := n.toNat_lt; change j.toNat+1<2^32; omega)] at hi'
              have eq : i=j := UInt32.toNat_inj.mp (by have : ¬i.toNat<j.toNat := old; change i.toNat<j.toNat+1 at hi'; omega)
              subst i; exact good
          obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp run
          exact ih pref tail
        · simp [good,invalid_loop,Option.bind_eq_bind] at run

      · exact fun i hi => prefixOk i (UInt32.lt_of_lt_of_le hi (UInt32.not_lt.mp more))

/-- Every encoded literal in an accepted row passed the production variable
check, including repeated words and the suffix after a possible tautology. -/
theorem input_valid {l m words at_ n fuel k out}
    (run : sat_read_clause l m words at_ n fuel = some (k,out)) (accepted : k≠SAT_NONE) :
    ValidInput l words at_ n := by
  unfold sat_read_clause at run
  cases scan : sat_read_clause.loop1 l m words at_ n 0 false true 0 fuel with
  | none => simp [scan] at run
  | some result =>
    obtain ⟨a,count,t,v,stop⟩ := result
    cases cleanup : sat_read_clause.loop2 l a count 0 fuel with
    | none => simp [scan,cleanup] at run
    | some z =>
      obtain ⟨a',j⟩ := z
      cases v <;> cases t <;> simp [scan,cleanup,sat_set] at run
      all_goals first | exact False.elim (accepted run.1.symm) | exact input_loop fuel (fun _ h => False.elim (by simpa using h)) scan

end Oak.SATPropagation.WatchLoad
