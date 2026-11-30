import Oak.SATLoadModelFrame
import Oak.SATReadNormalization

/-! The source loader's decisions for a retained row, from setting the wide
input flag through publication and treatment of an empty or unit clause. -/
namespace Oak.SATPropagation.FormulaLoad
open Oak WatchLoad SATEnqueue WatchVisit.Semantics

theorem classify_retained {l m out n c fuel} (s : LoaderState l m) (real : n≠SAT_NONE)
    (small : n.toNat≤l.vars.toNat) (valid : ∀ i, i<n.toNat → varIndex (get l m .scratch i)<l.vars.toNat)
    (run : classify l m n c fuel=some (out,true)) :
    (∀ a, ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a ∧ RupCheck.SatisfiesClause a (scratchClause l m n)) ∧
    ∀ v, v<l.vars.toNat → get l out .seen v=get l m .seen v := by
  let a := wideMem l m n
  have before : LoaderState l a := by
    dsimp [a,wideMem]; split
    · exact s.flag _ _ (by decide) (by decide)
    · exact s
  have same (r : Region) (other : r≠.state) (i : Nat) (hi : i<cap l r) :
      get l a r i=get l m r i := by
    dsimp [a,wideMem]; split
    · exact flag_other s _ _ (by decide) other i hi
    · rfl
  have equiv (b : RupCheck.Assignment) : ActiveDB.Completes l a b ↔ ActiveDB.Completes l m b := by
    dsimp [a,wideMem]; split
    · exact flag_completes s _ _ (by decide) (by decide) b
    · rfl
  have literal (i : Nat) (hi : i<n.toNat) : get l a .scratch i=get l m .scratch i :=
    same .scratch (by decide) _ (by change i<l.vars.toNat+1; omega)
  have validA (i : Nat) (hi : i<n.toNat) : varIndex (get l a .scratch i)<l.vars.toNat := literal i hi ▸ valid i hi
  have clause : scratchClause l a n=scratchClause l m n := by
    apply congrArg (List.map SATModel.literal)
    exact List.map_congr_left (fun i h => literal i (List.mem_range.mp h))
  rw [classify_eq,if_pos real] at run
  obtain ⟨⟨added,b⟩,ins,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨z,action,last⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨rfl,accepted⟩ := Prod.mk.inj (Option.some.inj last)
  have insReal : added≠SAT_NONE := bne_iff_ne.mp accepted
  have state := (before.insert small validA ins insReal).1
  have insert := before.insert_semantics small validA ins insReal
  simp only [accepted,Bool.and_true] at action
  have after :
      (∀ beta, ActiveDB.Completes l z beta ↔ ActiveDB.Completes l b beta) ∧
      ∀ v, v<l.vars.toNat → get l z .seen v=get l b .seen v := by
    split at action
    · rename_i one
      have eq : n=1 := beq_iff_eq.mp one
      subst n
      simp only [statusMem,show ((1:UInt32)==0)=false by decide,Bool.false_and,Bool.false_eq_true,if_false] at action
      apply unit_models state _ (insert.unit_holds rfl) action
      rw [insert.scratch 0 (by decide)]; exact validA 0 (by decide)
    · obtain rfl := Option.some.inj action
      unfold statusMem; split
      · exact ⟨flag_completes state _ _ (by decide) (by decide),
          flag_other state ST_STATUS SAT_UNSATISFIABLE (by decide) (r:=.seen) (by decide)⟩
      · exact ⟨fun _ => Iff.rfl,fun _ _ => rfl⟩
  exact ⟨fun beta => (after.1 beta).trans ((insert.completes beta).trans (by rw [equiv beta,clause])),
    fun v hv => (after.2 v hv).trans ((insert.seen v hv).trans (same .seen (by decide) v hv))⟩

/-- A successful iteration constrains the old database by the original input
row and leaves every seen mark ready for the next row. -/
theorem consume_models {l m words pos n c fuel out} (s : LoaderState l m) (clear : SeenClear l m)
    (nowrap : (pos+1).toNat+n.toNat≤2^32)
    (run : consume l m words pos n c fuel=some (out,true)) :
    SeenClear l out ∧ ∀ a, ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a ∧
      RupCheck.SatisfiesClause a ((SATModel.rawClause words (pos+1).toNat n.toNat).map SATModel.literal) := by
  obtain ⟨⟨k,b⟩,rd,act⟩ := Option.bind_eq_some_iff.mp run
  change classify l b k c fuel=some (out,true) at act
  by_cases real : k≠SAT_NONE
  · have norm := read_normalized s.layout clear nowrap rd (.inl real)
    obtain ⟨_,small,read⟩ := read_frame s.layout rd real
    have valid (i : Nat) (hi : i<k.toNat) : varIndex (get l b .scratch i)<l.vars.toNat := by
      obtain ⟨j,hj,eq⟩ := read.origin _ hi
      rw [eq]
      simpa only [UInt32.toNat_div,varIndex,show (2:UInt32).toNat=2 by rfl] using
        UInt32.lt_iff_toNat_lt.mp (input_valid rd real j hj)
    obtain ⟨models,unchanged⟩ := classify_retained (s.reader read) real small valid act
    refine ⟨fun v hv => (unchanged v hv).trans (norm.clear v hv),fun a => (models a).trans ?_⟩
    exact and_congr (frame_completes s (fun r i h hi => read.other r i h.1 h.2.1 hi) a) (norm.satisfies real a)
  · rw [classify_eq,if_neg real] at act
    obtain ⟨rfl,ok⟩ := Prod.mk.inj (Option.some.inj act)
    have address := WatchLoad.address s.layout .state (i:=ST_STATUS) (by change (8:Nat)<40; decide)
    change (l.state_at+ST_STATUS).toNat = addr l .state 8 at address
    have status : get l b .state 8≠SAT_MALFORMED := by rw [address] at ok; exact bne_iff_ne.mp ok
    have norm := read_normalized s.layout clear nowrap rd (.inr status)
    obtain ⟨_,_,_,read,_⟩ := nonmalformed_frame s.layout rd status
    refine ⟨norm.clear,fun a => (frame_completes s (fun r i h hi => read.other r i h.1 h.2.1 hi) a).trans ?_⟩
    exact ⟨fun p => ⟨p,norm.tautology (Classical.byContradiction real) a⟩,And.left⟩

end Oak.SATPropagation.FormulaLoad
