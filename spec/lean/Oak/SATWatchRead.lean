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

/-- Scratch entries point to actual input positions. All other retained
regions still contain their original words; seen and scratch are private
to this pass. -/
structure ReadFrame (l : SatLayout) (m a words : Array UInt32) (at_ n : UInt32) (k : Nat) : Prop where
  size : a.size=m.size
  other : ∀ r i, r≠.scratch → r≠.seen → i<cap l r → get l a r i=get l m r i
  origin : ∀ i, i<k → ∃ j : UInt32, j<n ∧ get l a .scratch i=inputWord words at_ j

private theorem seen_write {l m a words at_ n k} (p : Layout l m) (s : ReadFrame l m a words at_ n k)
    (bound : k≤cap l .scratch) (v : UInt32) (hv : v.toNat<l.vars.toNat) (w : UInt32) :
    ReadFrame l m (put l a .seen v.toNat w) words at_ n k := by
  refine ⟨by simp [put,s.size],?_,?_⟩
  · intro r i rs rv hi; rw [write_read p s.size _ _ hv hi,if_neg (fun h => rv h.1),s.other r i rs rv hi]
  · intro i hi
    rw [write_read p s.size _ _ hv (by omega : i<cap l .scratch),if_neg (by simp)]
    exact s.origin i hi

private theorem append_word {l m a words at_ n k} (p : Layout l m) (s : ReadFrame l m a words at_ n k)
    (bound : k<cap l .scratch) (j : UInt32) (hj : j<n) :
    ReadFrame l m (put l a .scratch k (inputWord words at_ j)) words at_ n (k+1) := by
  refine ⟨by simp [put,s.size],?_,?_⟩
  · intro r i rs rv hi; rw [write_read p s.size _ _ bound hi,if_neg (fun h => rs h.1),s.other r i rs rv hi]
  · intro i hi
    rw [write_read p s.size _ _ bound (by omega : i<cap l .scratch)]
    by_cases eq : i=k
    · exact ⟨j,hj,by simp [eq]⟩
    · simpa [eq] using s.origin i (by omega)

private theorem scan {l m words at_ n} (p : Layout l m) (input : ValidInput l words at_ n)
    (space : n.toNat≤cap l .scratch) (fuel : Nat) (a : Array UInt32) (k j : UInt32) (taut : Bool)
    (order : k.toNat≤j.toNat) (inside : j.toNat≤n.toNat) (s : ReadFrame l m a words at_ n k.toNat)
    {b count flag stop} (run : sat_read_clause.loop1 l a words at_ n k taut true j fuel = some (b,count,flag,true,stop)) :
    count.toNat≤n.toNat ∧ ReadFrame l m b words at_ n count.toNat := by
  induction fuel generalizing a k j taut with
  | zero => simp [sat_read_clause.loop1] at run
  | succ f ih =>
    by_cases more : j<n
    · have hj : j.toNat<n.toNat := more
      have incj : (j+1).toNat=j.toNat+1 := by rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by have := n.toNat_lt; change j.toNat+1<2^32; omega)]; rfl
      have inck : (k+1).toNat=k.toNat+1 := by rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by have := n.toNat_lt; change k.toNat+1<2^32; omega)]; rfl
      let lit := inputWord words at_ j
      let w := lit/2
      let mark := (1 : UInt32)+lit%2
      let v := a.getD (l.seen_at+w).toNat 0
      have good : w<l.vars := input j more
      simp only [sat_read_clause.loop1,more,decide_true,Bool.and_self,if_true] at run
      simp only [show words.getD (at_+j).toNat 0=lit from rfl,show lit/2=w from rfl,
        show 1+lit%2=mark from rfl,show a.getD (l.seen_at+w).toNat 0=v from rfl,
        good,decide_true,Bool.true_and] at run
      cases taut
      · by_cases fresh : v=0
        · simp only [Bool.not_false,if_true,beq_iff_eq,fresh,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
          have hs := address (p.of_size s.size) .seen (i:=w) good
          have hk := address (p.of_size s.size) .scratch (i:=k) (by omega)
          change (l.seen_at+w).toNat = _ at hs
          change (l.learnt_at+k).toNat = _ at hk
          have step := append_word p (seen_write p s (by omega) w good mark) (by omega) j more
          apply ih _ (k+1) (j+1) false (by omega) (by omega)
          · rwa [inck]
          · simpa only [hs,hk,put] using run
        · simp only [Bool.not_false,if_true,beq_iff_eq,if_neg fresh] at run
          by_cases same : v=mark
          all_goals
            simp only [Bool.not_false,if_true,beq_iff_eq,if_neg fresh,bne_iff_ne,same,not_true_eq_false,
              ne_eq,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
            exact ih _ k (j+1) _ (by omega) (by omega) s run
      · simp only [Bool.not_true,Bool.false_eq_true,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
        exact ih _ k (j+1) true (by omega) (by omega) s run
    · simp [sat_read_clause.loop1,more] at run
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run
      exact ⟨by omega,s⟩

private theorem clean {l m words at_ n} (p : Layout l m) (input : ValidInput l words at_ n)
    (space : n.toNat≤cap l .scratch) (fuel : Nat) (a : Array UInt32) (k j : UInt32)
    (bound : k.toNat≤n.toNat) (s : ReadFrame l m a words at_ n k.toNat) {out stop}
    (run : sat_read_clause.loop2 l a k j fuel=some (out,stop)) : ReadFrame l m out words at_ n k.toNat := by
  induction fuel generalizing a j with
  | zero => simp [sat_read_clause.loop2] at run
  | succ f ih =>
    by_cases more : j<k
    · have hj : j.toNat<k.toNat := more
      let lit := get l a .scratch j.toNat
      obtain ⟨ix,hix,e⟩ := s.origin j.toNat hj
      have good : lit/2<l.vars := by dsimp [lit]; rw [e]; exact input ix hix
      have hs := address (p.of_size s.size) .scratch (i:=j) (by omega)
      have hv := address (p.of_size s.size) .seen (i:=lit/2) good
      change (l.learnt_at+j).toNat = _ at hs
      change (l.seen_at+lit/2).toNat = _ at hv
      simp only [sat_read_clause.loop2,more,decide_true,if_true,hs] at run
      apply ih _ (j+1) (seen_write p s (by omega) (lit/2) good 0)
      simpa only [←hv,put] using run
    · simp [sat_read_clause.loop2,more] at run
      obtain ⟨rfl,rfl⟩ := run; exact s

/-- Accepted framed words populate scratch in the physical array used by the
next insertion. A frame of up to the scratch capacity may contain duplicates.
Literal-range validation itself has no such width restriction (input_valid). -/
theorem read_frame {l m words at_ n fuel k out} (p : Layout l m) (space : n.toNat≤cap l .scratch)
    (run : sat_read_clause l m words at_ n fuel=some (k,out)) (accepted : k≠SAT_NONE) :
    k.toNat≤n.toNat ∧ ReadFrame l m out words at_ n k.toNat := by
  have input := input_valid run accepted
  unfold sat_read_clause at run
  cases sc : sat_read_clause.loop1 l m words at_ n 0 false true 0 fuel with
  | none => simp [sc] at run
  | some result =>
    obtain ⟨a,count,t,v,stop⟩ := result
    cases cl : sat_read_clause.loop2 l a count 0 fuel with
    | none => simp [sc,cl] at run
    | some z =>
      obtain ⟨b,idx⟩ := z
      cases v <;> cases t <;> simp [sc,cl,sat_set] at run
      all_goals first | exact False.elim (accepted run.1.symm) | skip
      obtain ⟨rfl,rfl⟩ := run
      have initial : ReadFrame l m m words at_ n 0 := ⟨rfl,fun _ _ _ _ _ => rfl,fun _ h => by omega⟩
      have step := scan p input space fuel m 0 0 false (by simp) (by simp) initial sc
      exact ⟨step.1,clean p input space fuel a count 0 step.1 step.2 cl⟩

/-- Framing checked by sat_init (at_ points to the first literal). Every
retained literal is a real input array element with a valid variable. -/
theorem retained {l m words at_ n fuel k out} (p : Layout l m) (space : n.toNat≤cap l .scratch)
    (frame : at_.toNat+n.toNat≤words.size) (nowrap : at_.toNat+n.toNat≤2^32)
    (run : sat_read_clause l m words at_ n fuel=some (k,out)) (accepted : k≠SAT_NONE)
    {i : Nat} (hi : i<k.toNat) :
    ∃ j : UInt32, j<n ∧ at_.toNat+j.toNat<words.size ∧
      get l out .scratch i=words.getD (at_.toNat+j.toNat) 0 ∧ get l out .scratch i / 2<l.vars := by
  obtain ⟨j,hj,read⟩ := (read_frame p space run accepted).2.origin i hi
  have jlt : j.toNat<n.toNat := hj
  have val := input_valid run accepted j hj
  refine ⟨j,hj,by omega,?_,read ▸ val⟩
  simpa only [inputWord,UInt32.toNat_add,Nat.mod_eq_of_lt (by omega : at_.toNat+j.toNat<2^32)] using read

end Oak.SATPropagation.WatchLoad
