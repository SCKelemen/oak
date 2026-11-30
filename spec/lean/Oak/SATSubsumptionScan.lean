import Oak.SATSubsumptionScanExtracted

/-! Equivalence of the checked subsumption candidate loop and its prior
complete scan. The observations are the full-width work charge and the exact
action, including the pivot passed to strengthening. -/
namespace Oak.SATPropagation.Subsumption

private abbrev word (l : SatLayout) (a : Array UInt32) (s i : UInt32) :=
  a.getD ((l.store_at+s)+i).toNat 0
private abbrev tag (l : SatLayout) (a : Array UInt32) (q : UInt32) :=
  a.getD (l.seen_at+q/2).toNat 0
private abbrev Hit (q t : UInt32) := t=1+q%2
private def nextH (q t h : UInt32) := if Hit q t then h+1 else h
private def nextF (q t f : UInt32) := if ¬Hit q t ∧ t≠0 then f+1 else f
private def nextP (q t p : UInt32) := if ¬Hit q t ∧ t≠0 then q else p

private theorem full_step {l a s width h f p i fuel} (inside : i<width) :
    let q := word l a s i
    let t := tag l a q
    sat_full_candidate.loop1 l a s width h f p i (fuel+1) =
      sat_full_candidate.loop1 l a s width (nextH q t h) (nextF q t f) (nextP q t p) (i+1) fuel := by
  intro q t
  by_cases hit : Hit q t <;> by_cases zero : t=0 <;>
    simp only [sat_full_candidate.loop1,inside,decide_true,if_true,
      show a.getD ((l.store_at+s)+i).toNat 0=q from rfl,
      show a.getD (l.seen_at+q/2).toNat 0=t from rfl,
      beq_iff_eq,bne_iff_ne,←show Hit q t ↔ t=1+q%2 from Iff.rfl,hit,zero,nextH,nextF,nextP,
      not_true_eq_false,not_false_eq_true,false_and,true_and,if_false,
      Option.pure_def,Option.bind_eq_bind,Option.bind_some] <;> simp_all [Hit,Option.bind]

private theorem fast_step {l a s width need h f p i fuel cut} (inside : i<width)
    (guard : sat_subsumption_shortfall h width i need fuel=some cut) :
    let q := word l a s i
    let t := tag l a q
    sat_scan_candidate.loop1 l a s width need h f p i (fuel+1) =
      sat_scan_candidate.loop1 l a s width need (nextH q t h) (nextF q t f) (nextP q t p)
        (if ¬Hit q t ∧ cut=true then width else i+1) fuel := by
  intro q t
  by_cases hit : Hit q t <;> by_cases zero : t=0 <;> cases cut <;>
    simp only [sat_scan_candidate.loop1,inside,decide_true,if_true,
      show a.getD ((l.store_at+s)+i).toNat 0=q from rfl,
      show a.getD (l.seen_at+q/2).toNat 0=t from rfl,
      beq_iff_eq,bne_iff_ne,←show Hit q t ↔ t=1+q%2 from Iff.rfl,hit,zero,guard,nextH,nextF,nextP,
      not_true_eq_false,not_false_eq_true,false_and,true_and,and_false,and_true,if_false,Bool.false_eq_true,
      Option.pure_def,Option.bind_eq_bind,Option.bind_some] <;> simp_all [Hit,Option.bind]

private theorem inc {i width : UInt32} (h : i.toNat<width.toNat) :
    (i+1).toNat=i.toNat+1 := by
  rw [UInt32.toNat_add,UInt32.toNat_one,Nat.mod_eq_of_lt (by have := width.toNat_lt; omega)]

/-- A full suffix can add between zero and one hit per remaining word. The
last opposite literal and flip count are not constrained on this lemma. -/
private theorem full_suffix {l a s width h f p i fuel} (counted : h.toNat≤i.toNat) (ix : i≤width)
    (enough : width.toNat-i.toNat<fuel) :
    ∃ hf ff pf, sat_full_candidate.loop1 l a s width h f p i fuel=some (hf,ff,pf,width) ∧
      h.toNat≤hf.toNat ∧ hf.toNat≤h.toNat+(width.toNat-i.toNat) := by
  induction fuel generalizing i h f p with
  | zero => omega
  | succ fuel ih =>
    by_cases more : i<width
    · have inside := UInt32.lt_iff_toNat_lt.mp more
      have ni := inc inside
      let q := word l a s i
      let t := tag l a q
      have bound : h.toNat ≤ (nextH q t h).toNat ∧ (nextH q t h).toNat≤h.toNat+1 := by
        unfold nextH; split
        · rw [inc (width:=width) (by omega)]; omega
        · omega
      obtain ⟨hf,ff,pf,run,lo,hi⟩ := ih (i:=i+1) (h:=nextH q t h) (f:=nextF q t f) (p:=nextP q t p)
        (by omega) (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)
      exact ⟨hf,ff,pf,(full_step more).trans run,by omega,by omega⟩
    · have eq := UInt32.le_antisymm ix (UInt32.not_lt.mp more)
      subst i; exact ⟨h,f,p,by simp [sat_full_candidate.loop1],by omega,by omega⟩

inductive Action where
  | keep
  | subsume
  | strengthen (pivot : UInt32)
  deriving DecidableEq, Repr

def classify (needed hits flips pivot : UInt32) (room : Bool) : Action :=
  if hits=needed then .subsume else if hits+1=needed ∧ flips=1 ∧ room=true then .strengthen pivot else .keep

/-- Either every decision-local agrees, or neither scanner has enough hits
for subsumption or one-literal strengthening at any available capacity. -/
private def Agree (needed h f p h' f' p' : UInt32) : Prop :=
  (h=h' ∧ f=f' ∧ p=p') ∨ (h≠needed ∧ h+1≠needed ∧ h'≠needed ∧ h'+1≠needed)

private theorem agree_scan {l a s width need h f p i fuel} (counted : h.toNat≤i.toNat) (ix : i≤width)
    (enough : width.toNat-i.toNat<fuel) :
    ∃ h₁ f₁ p₁ h₂ f₂ p₂,
      sat_scan_candidate.loop1 l a s width need h f p i fuel=some (h₁,f₁,p₁,width) ∧
      sat_full_candidate.loop1 l a s width h f p i fuel=some (h₂,f₂,p₂,width) ∧
      Agree need h₁ f₁ p₁ h₂ f₂ p₂ := by
  induction fuel generalizing i h f p with
  | zero => omega
  | succ fuel ih =>
    by_cases more : i<width
    · have inside := UInt32.lt_iff_toNat_lt.mp more
      have ni := inc inside
      let q := word l a s i
      let t := tag l a q
      let hn := nextH q t h
      let fn := nextF q t f
      let pn := nextP q t p
      let cut := decide (h+(width-i)<need)
      have guard : sat_subsumption_shortfall h width i need fuel=some cut := rfl
      have fst := fast_step (l:=l) (a:=a) (s:=s) (f:=f) (p:=p) more guard
      have snd := full_step (l:=l) (a:=a) (s:=s) (h:=h) (f:=f) (p:=p) (fuel:=fuel) more
      change _=sat_scan_candidate.loop1 l a s width need hn fn pn (if ¬Hit q t ∧ cut=true then width else i+1) fuel at fst
      change _=sat_full_candidate.loop1 l a s width hn fn pn (i+1) fuel at snd
      have next : i+1≤width := UInt32.le_iff_toNat_le.mpr (by omega)
      have left : width.toNat-(i+1).toNat<fuel := by omega
      by_cases skip : ¬Hit q t ∧ cut=true
      · rw [if_pos skip] at fst
        have noHit : hn=h := by simp [hn,nextH,skip.1]
        obtain ⟨hf,ff,pf,full,lo,hi⟩ := full_suffix (l:=l) (a:=a) (s:=s) (h:=hn) (f:=fn) (p:=pn)
          (by rw [noHit]; omega) next left
        let extra := hf.toNat-h.toNat
        have diff : h.toNat+extra=hf.toNat := by dsimp [extra]; rw [noHit] at lo; omega
        have endHits : h+extra.toUInt32=hf := by
          apply UInt32.toNat_inj.mp; have bound := hf.toNat_lt
          simp [UInt32.toNat_add,Nat.toUInt32,
            Nat.mod_eq_of_lt (by omega : extra<2^32),diff]
        have stopped := guard.trans (congrArg some skip.2)
        have fastNo := no_action (extra:=0) counted inside stopped (by omega)
        have fullNo := no_action (extra:=extra) counted inside stopped (by rw [noHit,ni] at hi; omega)
        change h+0≠need ∧ h+0+1≠need at fastNo
        simp only [UInt32.add_zero] at fastNo
        rw [endHits] at fullNo
        obtain ⟨f',rfl⟩ : ∃ k, fuel=k+1 := by cases fuel <;> simp_all
        exact ⟨hn,fn,pn,hf,ff,pf,by rw [fst]; simp [sat_scan_candidate.loop1],snd.trans full,
          .inr ⟨noHit ▸ fastNo.1,noHit ▸ fastNo.2,fullNo⟩⟩
      · have counted' : hn.toNat≤(i+1).toNat := by
          rw [ni]; unfold hn nextH; split
          · rw [inc (width:=width) (by omega)]; omega
          · omega
        obtain ⟨h₁,f₁,p₁,h₂,f₂,p₂,fast,full,agree⟩ :=
          ih (i:=i+1) (h:=hn) (f:=fn) (p:=pn) counted' next left
        rw [if_neg skip] at fst
        exact ⟨_,_,_,_,_,_,fst.trans fast,snd.trans full,agree⟩
    · have eq := UInt32.le_antisymm ix (UInt32.not_lt.mp more)
      subst i
      exact ⟨h,f,p,h,f,p,by simp [sat_scan_candidate.loop1],by simp [sat_full_candidate.loop1],.inl ⟨rfl,rfl,rfl⟩⟩

/-- The exact room guard read before calling sat_strengthen. Word addition is
the same wrapping UInt32 operation as in the Oak caller. -/
def room (l : SatLayout) (a : Array UInt32) (width : UInt32) : Bool :=
  decide (a.getD (l.state_at+ST_CLAUSES).toNat 0 < l.clause_cap) &&
    decide (a.getD (l.state_at+ST_STORE_USED).toNat 0 + width ≤ l.store_cap)

/-- The unchanged source continuation may print a proof and mutate or fail.
Parameterization keeps its complete argument list and array observable. -/
abbrev Strengthen := SatLayout → Array UInt32 → UInt32 → UInt32 → UInt32 → Nat → Option (Unit × Array UInt32)

def applyAction (strengthen : Strengthen) (l : SatLayout) (a : Array UInt32) (d c : UInt32)
    (marked : Bool) (fuel : Nat) : Action → Option (Bool × Array UInt32)
  | .keep => some (marked,a)
  | .subsume =>
    let b := a.setIfInBounds (l.lock_at+d).toNat 2
    let pos := (l.state_at+ST_SUBSUMED).toNat
    some (true,b.setIfInBounds pos (b.getD pos 0+1))
  | .strengthen pivot => do
    let (_,out) ← strengthen l a d c pivot fuel
    pure (true,out)

theorem action_eq (strengthen : Strengthen) (l a d c needed width hits flips pivot marked fuel) :
    sat_candidate_action strengthen l a d c needed width hits flips pivot marked fuel =
      applyAction strengthen l a d c marked fuel (classify needed hits flips pivot (room l a width)) := by
  have roomEq : (decide (a.getD (l.state_at+ST_CLAUSES).toNat 0 < l.clause_cap) &&
      decide (a.getD (l.state_at+ST_STORE_USED).toNat 0 + width ≤ l.store_cap))=room l a width := rfl
  simp only [sat_candidate_action,sat_state,sat_set,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    beq_iff_eq]
  rw [roomEq]
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc]
  by_cases all : hits=needed
  · simp only [all,if_true,classify,applyAction,Option.bind_some]
  · by_cases one : hits+1=needed ∧ flips=1 ∧ room l a width=true
    · simp only [all,if_false,one,true_and,if_true,classify,applyAction]
      cases h : strengthen l a d c pivot fuel with
      | none => rfl
      | some r => cases r; rfl
    · simp only [all,one,if_false,classify,applyAction,Option.bind_some]

theorem charge (l a work width fuel) :
    sat_candidate_charge l a work width fuel=some (work+width,a) := rfl

/-- Each complete scan reaches precisely the width and yields the same
classification and strengthening pivot at any capacity. -/
theorem classification (l a start width needed fuel) (enough : width.toNat<fuel) :
    ∃ h₁ f₁ p₁ h₂ f₂ p₂,
      sat_scan_candidate.loop1 l a start width needed 0 0 0 0 fuel=some (h₁,f₁,p₁,width) ∧
      sat_full_candidate.loop1 l a start width 0 0 0 0 fuel=some (h₂,f₂,p₂,width) ∧
      ∀ capacity, classify needed h₁ f₁ p₁ capacity=classify needed h₂ f₂ p₂ capacity := by
  obtain ⟨h₁,f₁,p₁,h₂,f₂,p₂,fast,full,equivalent⟩ := agree_scan (l:=l) (a:=a) (s:=start)
    (width:=width) (need:=needed) (i:=0) (h:=0) (f:=0) (p:=0) (by decide)
    (by exact UInt32.zero_le) (by simpa using enough)
  refine ⟨_,_,_,_,_,_,fast,full,?_⟩
  intro capacity
  rcases equivalent with ⟨rfl,rfl,rfl⟩ | ⟨h₁,f₁,h₂,f₂⟩
  · rfl
  · simp [classify,h₁,f₁,h₂,f₂]

/-- Observable candidate execution, including the case of a failing
strengthening continuation. The returned triple carries the full-width work
counter, any_marked flag and complete resulting arena. -/
def execute (scan : Option (UInt32 × UInt32 × UInt32 × UInt32)) (strengthen : Strengthen)
    (l : SatLayout) (a : Array UInt32) (d c needed width work : UInt32) (marked : Bool) (fuel : Nat) :=
  do let (hits,flips,pivot,_) ← scan
     let (charged,b) ← sat_candidate_charge l a work width fuel
     let (changed,out) ← sat_candidate_action strengthen l b d c needed width hits flips pivot marked fuel
     pure (charged,changed,out)

/-- The sufficient fuel is the original full scan's maximum nesting depth.
No assumption is made about resident marks, room, initial work, or the
strengthening continuation's behavior. -/
theorem execution (strengthen : Strengthen) (l a d c start needed width work marked fuel)
    (enough : width.toNat<fuel) :
    execute (sat_scan_candidate.loop1 l a start width needed 0 0 0 0 fuel) strengthen l a d c needed width work marked fuel =
    execute (sat_full_candidate.loop1 l a start width 0 0 0 0 fuel) strengthen l a d c needed width work marked fuel := by
  obtain ⟨_,_,_,_,_,_,fast,full,eq⟩ := classification l a start width needed fuel enough
  simp only [execute,fast,full,charge,Option.bind_eq_bind,Option.bind_some,action_eq,eq]

end Oak.SATPropagation.Subsumption
