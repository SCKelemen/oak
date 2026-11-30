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
      all_goals first | exact False.elim (accepted run.1.symm) | exact input_loop fuel (fun _ h => False.elim (by simp at h)) scan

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

/-- A ghost list counts retained variables by physical nonzero marks.
No assumption is needed about the initial mark contents. -/
private structure Marks (l : SatLayout) (a : Array UInt32) (k : Nat) (keys : List Nat) : Prop where
  count : keys.length=k
  unique : keys.Nodup
  seen : ∀ v ∈ keys, v<l.vars.toNat ∧ get l a .seen v≠0

private theorem Marks.bound {l a k keys} (mks : Marks l a k keys) : k≤l.vars.toNat := by
  have h := mks.unique.length_le_of_subset (l₂:=List.range l.vars.toNat)
    (fun v hv => List.mem_range.mpr (mks.seen v hv).1)
  simpa [mks.count] using h

private theorem Marks.push {l a k keys} (p : Layout l a) (mks : Marks l a k keys) (v w lit : UInt32)
    (live : v.toNat<l.vars.toNat) (fresh : get l a .seen v.toNat=0) (mark : w≠0) :
    Marks l (put l (put l a .seen v.toNat w) .scratch k lit) (k+1) (v.toNat::keys) := by
  have room : k<cap l .scratch := by change k<l.vars.toNat+1; have := mks.bound; omega
  have absent : v.toNat ∉ keys := fun hv => (mks.seen _ hv).2 fresh
  refine ⟨by simp [mks.count],List.nodup_cons.mpr ⟨absent,mks.unique⟩,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with eq | member
  · subst x; refine ⟨live,?_⟩
    rw [write_read p (by simp [put]) .scratch .seen room live,write_read p rfl .seen .seen live live]
    simpa using mark
  · obtain ⟨hx,marked⟩ := mks.seen x member
    have ne : x≠v.toNat := by rintro rfl; exact absent member
    refine ⟨hx,?_⟩
    rw [write_read p (by simp [put]) .scratch .seen room hx,write_read p rfl .seen .seen live hx]
    simpa [ne] using marked

private theorem scan {l m words at_ n} (p : Layout l m) (input : ValidInput l words at_ n)
    (fuel : Nat) (a : Array UInt32) (k j : UInt32) (taut : Bool) (keys : List Nat) (marks : Marks l a k.toNat keys)
    (order : k.toNat≤j.toNat) (inside : j.toNat≤n.toNat) (s : ReadFrame l m a words at_ n k.toNat)
    {b count flag stop} (run : sat_read_clause.loop1 l a words at_ n k taut true j fuel = some (b,count,flag,true,stop)) :
    count.toNat≤n.toNat ∧ count.toNat≤l.vars.toNat ∧ ReadFrame l m b words at_ n count.toNat := by
  induction fuel generalizing a k j taut keys with
  | zero => simp [sat_read_clause.loop1] at run
  | succ f ih =>
    have keptRoom : k.toNat<cap l .scratch := by have := marks.bound; change _<l.vars.toNat+1; omega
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
          have nz : mark≠0 := by
            intro eq
            have eqN := congrArg UInt32.toNat eq
            simp only [mark,UInt32.toNat_add,UInt32.toNat_mod,UInt32.toNat_zero,
              show (2:UInt32).toNat=2 by rfl,show (1:UInt32).toNat=1 by rfl] at eqN
            omega
          have zero : get l a .seen w.toNat=0 := by
            change a.getD (l.seen_at+w).toNat 0=0 at fresh
            rwa [hs] at fresh
          have next := marks.push (p.of_size s.size) w mark lit good zero nz
          apply ih _ (k+1) (j+1) false (w.toNat::keys) (by rwa [inck]) (by omega) (by omega)
          · rwa [inck]
          · simpa only [hs,hk,put] using run
        · simp only [Bool.not_false,if_true,beq_iff_eq,if_neg fresh] at run
          by_cases same : v=mark
          all_goals
            simp only [bne_iff_ne,same,not_true_eq_false,
              ne_eq,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
            exact ih _ k (j+1) _ keys marks (by omega) (by omega) s run
      · simp only [Bool.not_true,Bool.false_eq_true,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
        exact ih _ k (j+1) true keys marks (by omega) (by omega) s run
    · simp [sat_read_clause.loop1,more] at run
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run
      exact ⟨by omega,marks.bound,s⟩

private theorem clean {l m words at_ n} (p : Layout l m) (input : ValidInput l words at_ n)
    (fuel : Nat) (a : Array UInt32) (k j : UInt32)
    (bound : k.toNat≤cap l .scratch) (s : ReadFrame l m a words at_ n k.toNat) {out stop}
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
next insertion. Repeated input words can exceed the scratch capacity. The
number retained fits because each retained variable has a distinct mark. -/
theorem read_frame {l m words at_ n fuel k out} (p : Layout l m)
    (run : sat_read_clause l m words at_ n fuel=some (k,out)) (accepted : k≠SAT_NONE) :
    k.toNat≤n.toNat ∧ k.toNat≤l.vars.toNat ∧ ReadFrame l m out words at_ n k.toNat := by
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
      have marks : Marks l m 0 [] := ⟨rfl,by simp,by simp⟩
      have step := scan p input fuel m 0 0 false [] marks (by simp) (by simp) initial sc
      exact ⟨step.1,step.2.1,clean p input fuel a count 0 (by change _≤l.vars.toNat+1; have := step.2.1; omega) step.2.2 cl⟩

/-- Framing checked by sat_init (at_ points to the first literal). Every
retained literal is a real input array element with a valid variable. -/
theorem retained {l m words at_ n fuel k out} (p : Layout l m)
    (frame : at_.toNat+n.toNat≤words.size) (nowrap : at_.toNat+n.toNat≤2^32)
    (run : sat_read_clause l m words at_ n fuel=some (k,out)) (accepted : k≠SAT_NONE)
    {i : Nat} (hi : i<k.toNat) :
    ∃ j : UInt32, j<n ∧ at_.toNat+j.toNat<words.size ∧
      get l out .scratch i=words.getD (at_.toNat+j.toNat) 0 ∧ get l out .scratch i / 2<l.vars := by
  obtain ⟨j,hj,read⟩ := (read_frame p run accepted).2.2.origin i hi
  have jlt : j.toNat<n.toNat := hj
  have val := input_valid run accepted j hj
  refine ⟨j,hj,by omega,?_,read ▸ val⟩
  simpa only [inputWord,UInt32.toNat_add,Nat.mod_eq_of_lt (by omega : at_.toNat+j.toNat<2^32)] using read

private theorem scan_size {l m words at_ n k t v j out count taut valid stop} (fuel : Nat)
    (run : sat_read_clause.loop1 l m words at_ n k t v j fuel=some (out,count,taut,valid,stop)) :
    out.size=m.size := by
  induction fuel generalizing m k t v j with
  | zero => simp [sat_read_clause.loop1] at run
  | succ f ih =>
    simp only [sat_read_clause.loop1] at run
    split at run
    · obtain ⟨⟨a,k',t'⟩,step,tail⟩ := Option.bind_eq_some_iff.mp run
      apply (ih tail).trans
      split at step
      · split at step
        · simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at step
          rw [←step.1]; simp
        · split at step <;> simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at step <;> rw [←step.1]
      · simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step; rw [←step.1]
    · simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
      exact run.1 ▸ rfl

private theorem clean_size {l m k j out stop} (fuel : Nat)
    (run : sat_read_clause.loop2 l m k j fuel=some (out,stop)) : out.size=m.size := by
  induction fuel generalizing m j with
  | zero => simp [sat_read_clause.loop2] at run
  | succ f ih =>
    simp only [sat_read_clause.loop2] at run
    split at run
    · exact (ih run).trans (by simp)
    · simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run; exact run.1 ▸ rfl

/-- A nonmalformed return either retained a bounded row or skipped a tautology.
In both cases all other physical tables retain their contents. -/
theorem nonmalformed_frame {l m words at_ n fuel k out} (p : Layout l m)
    (run : sat_read_clause l m words at_ n fuel=some (k,out))
    (status : get l out .state 8≠SAT_MALFORMED) :
    ∃ kept : UInt32, (k=kept ∨ k=SAT_NONE) ∧ kept.toNat≤l.vars.toNat ∧
      ReadFrame l m out words at_ n kept.toNat ∧ ValidInput l words at_ n := by
  unfold sat_read_clause at run
  cases sc : sat_read_clause.loop1 l m words at_ n 0 false true 0 fuel with
  | none => simp [sc] at run
  | some result =>
    obtain ⟨a,count,t,v,stop⟩ := result
    cases cl : sat_read_clause.loop2 l a count 0 fuel with
    | none => simp [sc,cl] at run
    | some z =>
      obtain ⟨b,idx⟩ := z
      cases v
      · simp [sc,cl,sat_set] at run
        obtain ⟨rfl,rfl⟩ := run
        have sz := (clean_size fuel cl).trans (scan_size fuel sc)
        have sa := address p .state (i:=ST_STATUS) (by change (8:Nat)<40; decide)
        change (l.state_at+ST_STATUS).toNat=addr l .state 8 at sa
        apply False.elim; apply status
        rw [UInt32.toNat_add] at sa
        rw [sa]
        simp [get,Array.getD_eq_getD_getElem?,sz ▸ (p.fits .state 8 (by simp [cap])).1]
      · have input := input_loop fuel (fun _ h => False.elim (by simp at h)) sc
        have initial : ReadFrame l m m words at_ n 0 := ⟨rfl,fun _ _ _ _ _ => rfl,fun _ h => by omega⟩
        have marks : Marks l m 0 [] := ⟨rfl,by simp,by simp⟩
        have step := scan p input fuel m 0 0 false [] marks (by simp) (by simp) initial sc
        have frame := clean p input fuel a count 0 (by change _≤l.vars.toNat+1; have := step.2.1; omega) step.2.2 cl
        cases t <;> simp [sc,cl] at run <;> obtain ⟨rfl,rfl⟩ := run
        · exact ⟨_,Or.inl rfl,step.2.1,frame,input⟩
        · exact ⟨_,Or.inr rfl,step.2.1,frame,input⟩

end Oak.SATPropagation.WatchLoad
