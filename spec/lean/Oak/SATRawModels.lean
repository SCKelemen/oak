import Oak.SATLoadRowModels
import Oak.SATLoadedPropagation

/-! Models of an accepted source-load are exactly the models of the independently
decoded input. Total assignments are compared pointwise, including formulas
whose loader immediately records an empty clause or contradictory units. -/
namespace Oak.SATPropagation.FormulaLoad
open Oak WatchLoad WatchVisit.Semantics

abbrev SatisfiesWords (a : RupCheck.Assignment) (row : List UInt32) :=
  RupCheck.SatisfiesClause a (row.map SATModel.literal)

theorem database_models (a : RupCheck.Assignment) (rows : List (List UInt32)) :
    RupCheck.Models a (SATModel.database rows) ↔ ∀ row ∈ rows, SatisfiesWords a row := by
  constructor
  · intro models row member
    obtain ⟨i,lookup⟩ := List.mem_iff_getElem?.mp member
    apply models (i+1)
    simp [SATModel.database,lookup]
  · intro all id c lookup
    unfold SATModel.database at lookup
    split at lookup
    · contradiction
    · cases found : rows[id-1]? with
      | none => simp [found] at lookup
      | some row =>
        obtain rfl : row.map SATModel.literal=c := by simpa [found] using lookup
        exact all _ (List.mem_of_getElem? found)

private theorem framed {l words} (size : words.size < 2^32) (accepted : LoadInitialization.valid l words = true) :
    SATModel.Framed words := by
  have head := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
  simp only [LoadInitialization.valid,head,Bool.true_and,if_true,Bool.and_eq_true,beq_iff_eq] at accepted
  simp only [LoadInitialization.header,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at head
  have len : (LoadInitialization.length words).toNat=words.size := Nat.mod_eq_of_lt size
  have bound := UInt32.le_iff_toNat_le.mp head.1.1
  have body := congrArg UInt32.toNat accepted.2
  rw [UInt32.toNat_sub_of_le _ _ head.1.1,len] at body
  exact ⟨len ▸ bound,head.1.2,accepted.1,body⟩

/-- Extend an exact decoded prefix by its next real frame. Both endpoints
are natural offsets into the supplied word array. -/
private theorem decode_snoc (words : Array UInt32) (first count : Nat) {rows pos}
    (parsed : SATModel.decodeClauses words first count=some (rows,pos))
    (lengthWord : pos<words.size) (fits : pos+1+(words.getD pos 0).toNat≤words.size) :
    SATModel.decodeClauses words first (count+1)=some
      (rows++[SATModel.rawClause words (pos+1) (words.getD pos 0).toNat],pos+1+(words.getD pos 0).toNat) := by
  induction count generalizing first rows with
  | zero =>
    simp only [SATModel.decodeClauses,Option.some.injEq,Prod.mk.injEq] at parsed
    obtain ⟨rfl,rfl⟩ := parsed
    simp only [SATModel.decodeClauses,if_pos lengthWord,if_pos fits,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.nil_append]
  | succ n ih =>
    have hasLength : first < words.size := by
      apply Classical.byContradiction; intro absent
      simp only [SATModel.decodeClauses,if_neg absent] at parsed; contradiction
    have inBounds : first+1+(words.getD first 0).toNat ≤ words.size := by
      apply Classical.byContradiction; intro short
      simp only [SATModel.decodeClauses,if_pos hasLength,if_neg short] at parsed; contradiction
    simp only [SATModel.decodeClauses,if_pos hasLength,if_pos inBounds] at parsed
    obtain ⟨⟨tail,endpoint⟩,dec,read⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
    have next := ih _ dec
    rw [SATModel.decodeClauses,if_pos hasLength,if_pos inBounds,next]
    rfl

private structure PrefixModels (l : SatLayout) (m words : Array UInt32) (pos count : UInt32) : Prop where
  state : LoaderState l m
  clear : SeenClear l m
  decoded : ∃ rows, SATModel.decodeClauses words 8 count.toNat=some (rows,pos.toNat) ∧
    ∀ a, ActiveDB.Completes l m a ↔ ∀ row ∈ rows, SatisfiesWords a row

private theorem first {l initial m words} (seed : LoadInitialization.Seed l initial m words)
    (s : LoaderState l m) : PrefixModels l m words LRAT_HEADER_WORDS 0 := by
  refine ⟨s,seed.seen,[],rfl,?_⟩
  have count : ActiveDB.count l m=0 := by
    simpa only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,Nat.add_zero,UInt32.toNat_zero]
      using congrArg UInt32.toNat (seed.zeroState 0 (by decide))
  intro a
  have ext : Extends l m a := fun v hv => by
    rw [show value l m v = 0 from seed.assign v hv]
    simp
  simp [ActiveDB.Completes,ActiveDB.Models,count,ext]

private theorem more {l m words pos c fuel out} (prev : PrefixModels l m words pos c)
    (index : c.toNat+1 < 2^32) (inputSize : words.size<2^32)
    (inFrame : pos < LoadInitialization.length words)
    (fits : pos.toNat+1+(words.getD pos.toNat 0).toNat ≤ (LoadInitialization.length words).toNat)
    (run : consume l m words pos (words.getD pos.toNat 0) c fuel=some (out,true)) :
    PrefixModels l out words (pos+1+words.getD pos.toNat 0) (c+1) := by
  let n := words.getD pos.toNat 0
  change pos.toNat+1+n.toNat ≤ _ at fits
  have len : (LoadInitialization.length words).toNat=words.size := Nat.mod_eq_of_lt inputSize
  rw [len] at fits
  have one : (pos+1).toNat=pos.toNat+1 := Backtrack.addAddr _ _ (by change pos.toNat+1<2^32; omega)
  have finish : (pos+1+n).toNat=pos.toNat+1+n.toNat := by
    rw [Backtrack.addAddr _ _ (by rw [one]; omega),one]
  have nowrap : (pos+1).toNat+n.toNat ≤ 2^32 := by rw [one]; omega
  have next := consume_models prev.state prev.clear nowrap run
  obtain ⟨rows,parse,equiv⟩ := prev.decoded
  have extended := decode_snoc words 8 c.toNat parse (by have := UInt32.lt_iff_toNat_lt.mp inFrame; omega) fits
  refine ⟨consume_preserves prev.state run,next.1,rows++[SATModel.rawClause words (pos.toNat+1) n.toNat],?_,?_⟩
  · change SATModel.decodeClauses words 8 (c+1).toNat=some (_, (pos+1+n).toNat)
    rw [Backtrack.addAddr c 1 index,finish]
    exact extended
  · intro a
    rw [next.2 a,equiv a,one]
    simp only [List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨old,new⟩ row (member | rfl)
      · exact old _ member
      · exact new
    · intro h
      exact ⟨fun row hr => h row (Or.inl hr),h _ (Or.inr rfl)⟩

/-- The raw Oak slice has a representable UInt32 word length. Allocation and
a successful load suffice to recover the independent decoder and exactly
the same truth value for every total Boolean assignment. -/
theorem raw_models {vars clauses store record : UInt32} {allocationFuel : Nat}
    {l initial words budget quiet fuel out}
    (admit : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l)
    (room : l.total.toNat ≤ initial.size) (inputSize : words.size<2^32)
    (run : sat_load_formula_pass l initial words budget quiet fuel = some (true,out)) :
    ∃ rows, SATModel.decodeFormula words=some rows ∧
      ∀ a, ActiveDB.Completes l out a ↔ RupCheck.Models a (SATModel.database rows) := by
  obtain ⟨header,m,c,seed,state,execution⟩ := LoadInitialization.accepted_state admit made room run
  have trace := accepted execution (by simp) (fun mem pos id => PrefixModels l mem words pos id)
    (first seed state) (fun _ _ _ _ _ h live inside fit step =>
      more h (by have bound := UInt32.lt_iff_toNat_lt.mp live; have := (words.getD 2 0).toNat_lt; omega)
        inputSize inside fit step)
  obtain ⟨rows,parsed,models⟩ := trace.2.2.decoded
  rw [trace.2.1] at parsed
  have len : (LoadInitialization.length words).toNat=words.size := Nat.mod_eq_of_lt inputSize
  rw [len] at parsed
  exact ⟨rows,by rw [SATModel.decodeFormula,if_pos (framed inputSize header),parsed]; simp,
    fun a => (models a).trans (database_models a rows).symm⟩

/-- At the proven recursion bound the actual propagator returns. Its models
are exactly the raw formula’s models, even if the successful load enqueued units. -/
theorem raw_propagation {vars clauses store record : UInt32} {allocationFuel : Nat}
    {l initial words budget quiet loadFuel m fuel}
    (admit : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l)
    (room : l.total.toNat ≤ initial.size) (inputSize : words.size<2^32)
    (load : sat_load_formula_pass l initial words budget quiet loadFuel = some (true,m))
    (enough : WatchTotality.fuelBound l 0 ≤ fuel) :
    ∃ rows c out, SATModel.decodeFormula words=some rows ∧ sat_propagate l m fuel=some (c,out) ∧
      (∀ a, ActiveDB.Completes l out a ↔ RupCheck.Models a (SATModel.database rows)) ∧
      ((c=SAT_NONE ∧ Queue.word l out ST_QHEAD=Queue.word l out ST_TRAIL_LEN) ∨
       (c≠SAT_NONE ∧ c.toNat<ActiveDB.count l out ∧ ¬∃ a, RupCheck.Models a (SATModel.database rows))) := by
  obtain ⟨rows,decode,raw⟩ := raw_models admit made room inputSize load
  obtain ⟨c,out,run,_,_,same,outcome⟩ := WatchReachability.loaded_outcome admit made room load enough
  refine ⟨rows,c,out,decode,run,fun a => (same a).trans (raw a),?_⟩
  rcases outcome with drained | ⟨real,live,_,refuted⟩
  · exact Or.inl drained
  · exact Or.inr ⟨real,live,fun ⟨a,h⟩ => refuted ⟨a,(raw a).2 h⟩⟩

/-- A conflict reached by unit propagation from a freshly loaded formula
refutes that raw formula, including any tautologies and duplicate literals. -/
theorem raw_conflict {vars clauses store record : UInt32} {allocationFuel : Nat}
    {l initial words budget quiet loadFuel m fuel c out}
    (admit : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l)
    (room : l.total.toNat ≤ initial.size) (inputSize : words.size<2^32)
    (load : sat_load_formula_pass l initial words budget quiet loadFuel = some (true,m))
    (propagate : sat_propagate l m fuel = some (c,out)) (conflict : c≠SAT_NONE) :
    ∃ rows, SATModel.decodeFormula words=some rows ∧ ¬∃ a, RupCheck.Models a (SATModel.database rows) := by
  obtain ⟨rows,decoded,same⟩ := raw_models admit made room inputSize load
  refine ⟨rows,decoded,?_⟩
  rintro ⟨a,model⟩
  exact WatchTraversal.unsatisfiable_of_conflict (WatchReachability.loaded admit made room load).world
    propagate conflict ⟨a,(same a).2 model⟩

end Oak.SATPropagation.FormulaLoad
