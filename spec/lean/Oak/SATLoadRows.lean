import Oak.SATLoadFrame
import Oak.SATFormulaLoad

/-! Compose the actual clause reader, insertion, status writes and unit enqueue
at one successful iteration of the framed formula loader. -/
namespace Oak.SATPropagation.FormulaLoad
open Oak WatchLoad SATEnqueue WatchVisit.Semantics

private theorem flagScratch {l m} (s : LoaderState l m) (k x : UInt32) (hk : k.toNat<40)
    {i : Nat} (hi : i<cap l .scratch) :
    get l (setState l m k x) .scratch i=get l m .scratch i := by
  have ad := address s.layout .state (i:=k) hk
  change (l.state_at+k).toNat = _ at ad
  unfold setState
  rw [ad]
  change get l (put l m .state k.toNat x) .scratch i=_
  rw [write_read s.layout rfl .state .scratch hk hi]
  simp

private theorem unit {l m out c fuel} (s : LoaderState l m) (live : c.toNat<ActiveDB.count l m)
    (valid : varIndex (get l m .scratch 0)<l.vars.toNat) (run : unitAction l m c fuel=some out) :
    LoaderState l out := by
  let w := m.getD l.learnt_at.toNat 0
  have good : varIndex w<l.vars.toNat := by simpa only [WatchLoad.get,addr,base,Nat.add_zero,w] using valid
  have ad := address s.layout .assign (i:=w/2) (by simpa only [UInt32.toNat_div,show (2:UInt32).toNat=2 by rfl,cap,varIndex] using good)
  change (l.assign_at+w/2).toNat = _ at ad
  unfold unitAction at run
  change (if m.getD (l.assign_at+w/2).toNat 0 == 0 then _ else _) = _ at run
  split at run
  · rename_i free
    have zero : value l m (varIndex w)=0 := by
      rw [ad] at free
      simpa only [beq_iff_eq,addr,base,UInt32.toNat_div,show (2:UInt32).toNat=2 by rfl,value,varIndex] using free
    obtain ⟨⟨u,a⟩,ran,last⟩ := Option.bind_eq_some_iff.mp run
    cases u
    obtain rfl : a=out := Option.some.inj last
    exact s.enqueue good zero live ran
  · split at run
    · exact (Option.some.inj run) ▸ s
    · exact (Option.some.inj run) ▸ s.flag ST_PENDING c (by decide) (by decide)

private def wideMem (l : SatLayout) (m : Array UInt32) (k : UInt32) :=
  if 3<k then setState l m ST_WIDE_INPUT 1 else m
private def statusMem (l : SatLayout) (m : Array UInt32) (k : UInt32) (ok : Bool) :=
  if k == 0 && ok then setState l m ST_STATUS SAT_UNSATISFIABLE else m

private theorem classify_eq (l a k c fuel) : classify l a k c fuel =
    if k≠SAT_NONE then do
      let (added,b) ← sat_add_learnt l (wideMem l a k) k (c+1) fuel
      let ok := added != SAT_NONE
      let m := statusMem l b k ok
      let out ← (if k == 1 && ok then unitAction l m added fuel else pure m)
      pure (out,ok)
    else pure (a,a.getD (l.state_at+ST_STATUS).toNat 0 != SAT_MALFORMED) := by
  by_cases real : k≠SAT_NONE
  · by_cases wide : 3<k <;>
      simp only [classify,bne_iff_ne,if_true,wideMem,wide,decide_true,decide_false,
        Bool.false_eq_true,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some,statusMem,if_pos real] <;>
      (apply congrArg; funext z; split <;> split <;> rfl)
  · simp [classify,real]

/-- The induction step uses the concrete insert contract, including the
new row's live ID and the exact scratch value subsequently enqueued. -/
theorem consume_preserves {l m words at_ n c fuel out} (s : LoaderState l m)
    (insertRun : ∀ {b k id f added next}, LoaderState l b → k.toNat≤l.vars.toNat →
      (∀ i : Nat, i<k.toNat → varIndex (get l b .scratch i)<l.vars.toNat) →
      sat_add_learnt l b k id f=some (added,next) → added≠SAT_NONE →
      LoaderState l next ∧ added.toNat<ActiveDB.count l next ∧
        ∀ i : Nat, i<k.toNat → get l next .scratch i=get l b .scratch i)
    (run : consume l m words at_ n c fuel=some (out,true)) : LoaderState l out := by
  obtain ⟨⟨k,a⟩,rd,act⟩ := Option.bind_eq_some_iff.mp run
  change classify l a k c fuel=some (out,true) at act
  rw [classify_eq] at act
  split at act
  · rename_i real
    obtain ⟨within,small,read⟩ := read_frame s.layout rd real
    have state := s.reader read
    have all (i : Nat) (hi : i<k.toNat) : varIndex (get l a .scratch i)<l.vars.toNat := by
      obtain ⟨j,hj,eq⟩ := read.origin _ hi
      rw [eq]
      simpa only [UInt32.toNat_div,varIndex,show (2:UInt32).toNat=2 by rfl] using UInt32.lt_iff_toNat_lt.mp (input_valid rd real j hj)
    have wideState : LoaderState l (wideMem l a k) := by
      unfold wideMem; split
      · exact state.flag _ _ (by decide) (by decide)
      · exact state
    have wideWords (i : Nat) (hi : i<k.toNat) : varIndex (get l (wideMem l a k) .scratch i)<l.vars.toNat := by
      unfold wideMem; split
      · rw [flagScratch state _ _ (by decide) (by change i<l.vars.toNat+1; omega)]; exact all _ hi
      · exact all _ hi
    obtain ⟨⟨added,b⟩,addedRun,after⟩ := Option.bind_eq_some_iff.mp act
    obtain ⟨v,unitRun,success⟩ := Option.bind_eq_some_iff.mp after
    have ⟨eq,ok⟩ := Prod.mk.inj (Option.some.inj success)
    subst v
    have realID : added≠SAT_NONE := bne_iff_ne.mp ok
    obtain ⟨inserted,live,scratch⟩ := insertRun wideState small wideWords addedRun realID
    simp only [ok,Bool.and_true] at unitRun
    split at unitRun
    · rename_i one
      have k1 : k=1 := beq_iff_eq.mp one
      subst k
      simp only [statusMem,show ((1:UInt32)==0)=false by decide,Bool.false_and,Bool.false_eq_true,if_false] at unitRun
      apply unit inserted live _ unitRun
      rw [scratch 0 (by decide)]; exact wideWords 0 (by decide)
    · have state' : LoaderState l (statusMem l b k true) := by
        unfold statusMem; split
        · exact inserted.flag _ _ (by decide) (by decide)
        · exact inserted
      exact (Option.some.inj unitRun) ▸ state'
  · obtain ⟨rfl,okay⟩ := Prod.mk.inj (Option.some.inj act)
    have ad := address s.layout .state (i:=ST_STATUS) (by change (8:Nat)<40; decide)
    change (l.state_at+ST_STATUS).toNat=addr l .state 8 at ad
    have clean : get l a .state 8≠SAT_MALFORMED := by rw [ad] at okay; exact bne_iff_ne.mp okay
    obtain ⟨_,_,_,frame,_⟩ := nonmalformed_frame s.layout rd clean
    exact s.reader frame

end Oak.SATPropagation.FormulaLoad
