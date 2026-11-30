import Oak.SATBacktrackHeap
import Oak.SATModelSoundness
import Oak.SATWatchRead

/-! Clause normalization and cleanup in the extracted framed SAT reader. -/
namespace Oak.SATPropagation.WatchLoad
open Oak

def SeenClear (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ v, v < l.vars.toNat → get l m .seen v = 0

private abbrev key (x : UInt32) := (x/2).toNat
private abbrev mark (x : UInt32) := (1 : UInt32) + x%2
private abbrev Satisfied (a : RupCheck.Assignment) (xs : List UInt32) :=
  RupCheck.SatisfiesClause a (xs.map SATModel.literal)

private theorem mark_nat (x : UInt32) : (mark x).toNat = 1 + x.toNat % 2 := by
  simp only [mark,UInt32.toNat_add,UInt32.toNat_one,UInt32.toNat_mod,show (2:UInt32).toNat=2 by rfl]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem same_word {x y : UInt32} (v : key x=key y) (b : mark x=mark y) : x=y := by
  have bits := congrArg UInt32.toNat b
  rw [mark_nat,mark_nat] at bits
  simp only [key,UInt32.toNat_div,show (2:UInt32).toNat=2 by rfl] at v
  exact UInt32.toNat_inj.mp (by omega)

private theorem opposite {x y : UInt32} (v : key x=key y) (b : mark x≠mark y) (a : RupCheck.Assignment) :
    RupCheck.Holds a (SATModel.literal x) ∨ RupCheck.Holds a (SATModel.literal y) := by
  have bits (z : UInt32) : z%2=0 ∨ z%2=1 := by
    have := Nat.mod_lt z.toNat (by decide : 0<2)
    rw [←UInt32.toNat_inj (a:=z%2) (b:=0),←UInt32.toNat_inj (a:=z%2) (b:=1)]
    simp only [UInt32.toNat_mod,UInt32.toNat_zero,UInt32.toNat_one,show (2:UInt32).toNat=2 by rfl]; omega
  change a (key x) = (x%2 == 1) ∨ a (key y) = (y%2 == 1)
  rw [v]
  rcases bits x with bx|bx <;> rcases bits y with by'|by' <;> cases val : a (key y) <;>
    simp_all [mark]

private theorem sat_iff {a xs} : Satisfied a xs ↔ ∃ x ∈ xs, RupCheck.Holds a (SATModel.literal x) := by
  simp only [RupCheck.SatisfiesClause,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,ok⟩; exact ⟨x,h,ok⟩
  · rintro ⟨x,h,ok⟩; exact ⟨_,⟨x,h,rfl⟩,ok⟩

private theorem raw_succ (a : Array UInt32) (at_ n : Nat) : SATModel.rawClause a at_ (n+1) =
    SATModel.rawClause a at_ n ++ [a.getD (at_+n) 0] := by
  simp [SATModel.rawClause,List.range_succ]

private def Stored (l : SatLayout) (a : Array UInt32) (xs : List UInt32) : Prop :=
  ∀ i (hi : i<xs.length), get l a .scratch i=xs[i]

private theorem Stored.raw {l a xs} (h : Stored l a xs) : SATModel.rawClause a l.learnt_at.toNat xs.length=xs := by
  apply List.ext_getElem
  · simp [SATModel.rawClause]
  · intro i hi hj; simpa [SATModel.rawClause,get,addr,base] using h i hj

private structure Table (l : SatLayout) (a : Array UInt32) (xs : List UInt32) : Prop where
  layout : Layout l a
  stored : Stored l a xs
  unique : (xs.map key).Nodup
  tracks : ∀ x ∈ xs, key x<l.vars.toNat ∧ get l a .seen (key x)=mark x
  source : ∀ v, v<l.vars.toNat → get l a .seen v≠0 → ∃ x∈xs, key x=v

private theorem Table.bound {l a xs} (t : Table l a xs) : xs.length≤l.vars.toNat := by
  have sub : xs.map key ⊆ List.range l.vars.toNat := by
    intro v hv; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv; exact List.mem_range.mpr (t.tracks _ hx).1
  simpa using t.unique.length_le_of_subset sub

private theorem Table.push {l a xs} (t : Table l a xs) (x : UInt32) (hx : key x<l.vars.toNat)
    (fresh : get l a .seen (key x)=0) :
    Table l (put l (put l a .seen (key x) (mark x)) .scratch xs.length x) (xs++[x]) := by
  let b := put l a .seen (key x) (mark x)
  let c := put l b .scratch xs.length x
  have room : xs.length<cap l .scratch := by have := t.bound; change _<l.vars.toNat+1; omega
  have absent : key x ∉ xs.map key := by
    intro mem; obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    have val := (t.tracks _ hy).2
    rw [eq,fresh] at val
    have := (congrArg UInt32.toNat val).trans (mark_nat y)
    change 0 = _ at this; omega
  have seen (v : Nat) (hv : v<l.vars.toNat) : get l c .seen v =
      if v=key x then mark x else get l a .seen v := by
    dsimp only [c,b]
    rw [write_read t.layout (by simp [put]) .scratch .seen room hv,write_read t.layout rfl .seen .seen hx hv]
    simp
  refine ⟨t.layout.of_size (by simp [put]),?_,?_,?_,?_⟩
  · intro i hi
    rw [write_read t.layout (by simp [put]) .scratch .scratch room (by simpa [cap] using (show i<l.vars.toNat+1 by have := t.bound; simp at hi; omega) : i<cap l .scratch)]
    by_cases eq : i=xs.length
    · subst i; simp
    · have old : i<xs.length := by simp at hi; omega
      simp only [eq,and_false,if_false]
      rw [write_read t.layout rfl .seen .scratch hx (by omega : i<cap l .scratch)]
      simpa [old,List.getElem_append] using t.stored i old
  · simpa [List.nodup_append,absent] using And.intro t.unique absent
  · intro y hy; rcases List.mem_append.mp hy with hy | one
    · obtain ⟨hv,marks⟩ := t.tracks _ hy
      have ne : key y≠key x := fun eq => absent (List.mem_map.mpr ⟨y,hy,eq⟩)
      exact ⟨hv,by rw [seen _ hv,if_neg ne,marks]⟩
    · have eq : y=x := by simpa using one
      subst y; exact ⟨hx,by change get l c .seen _ = _; rw [seen _ hx,if_pos rfl]⟩
  · intro v hv nzero
    by_cases eq : v=key x
    · exact ⟨x,by simp,eq.symm⟩
    · rw [seen _ hv,if_neg eq] at nzero
      obtain ⟨y,hy,ey⟩ := t.source _ hv nzero
      exact ⟨y,List.mem_append_left _ hy,ey⟩

/-- Two raw words select the same variable and the two different polarities. -/
def Complementary (xs : List UInt32) : Prop :=
  ∃ x∈xs, ∃ y∈xs, x/2=y/2 ∧ x%2≠y%2

theorem Complementary.satisfies {xs} (h : Complementary xs) (a : RupCheck.Assignment) :
    RupCheck.SatisfiesClause a (xs.map SATModel.literal) := by
  obtain ⟨x,hx,y,hy,v,b⟩ := h
  have ke := congrArg UInt32.toNat v
  have bit : mark x≠mark y := fun eq => b (congrArg (fun w : UInt32 => w%2) (same_word ke eq))
  rcases opposite ke bit a with ok|ok
  · exact sat_iff.mpr ⟨x,hx,ok⟩
  · exact sat_iff.mpr ⟨y,hy,ok⟩

private def Meaning (taut : Bool) (xs raw : List UInt32) : Prop :=
  if taut then Complementary raw else ∀ x, x∈xs ↔ x∈raw

private theorem Meaning.hit {xs raw x y} (h : Meaning false xs raw) (hy : y∈xs)
    (v : key y=key x) (bit : mark y≠mark x) : Meaning true xs (raw++[x]) :=
  ⟨y,List.mem_append_left _ ((h y).mp hy),x,by simp,UInt32.toNat_inj.mp v,fun eq => bit (by simp only [mark,eq])⟩

private theorem Meaning.more {xs raw x} (h : Meaning true xs raw) : Meaning true xs (raw++[x]) := by
  obtain ⟨y,hy,z,hz,both⟩ := h
  exact ⟨y,List.mem_append_left _ hy,z,List.mem_append_left _ hz,both⟩

private theorem Meaning.repeat {xs raw x} (h : Meaning false xs raw) (present : x∈xs) :
    Meaning false xs (raw++[x]) := by
  intro y; simp only [List.mem_append,List.mem_singleton]
  exact ⟨fun hy => Or.inl ((h y).mp hy),fun hyp => hyp.elim (h y).mpr (fun eq => eq ▸ present)⟩

private theorem Meaning.keep {xs raw x} (h : Meaning false xs raw) : Meaning false (xs++[x]) (raw++[x]) := by
  intro y; simp only [List.mem_append,List.mem_singleton,h y]

private theorem scan {l words at_ n b count t valid stop}
    (input : ValidInput l words at_ n) (nowrap : at_.toNat+n.toNat≤2^32)
    (fuel : Nat) (a : Array UInt32) (xs : List UInt32) (k j : UInt32) (taut : Bool)
    (table : Table l a xs) (len : xs.length=k.toNat) (order : k.toNat≤j.toNat) (inside : j.toNat≤n.toNat)
    (meaning : Meaning taut xs (SATModel.rawClause words at_.toNat j.toNat))
    (run : sat_read_clause.loop1 l a words at_ n k taut true j fuel=some (b,count,t,valid,stop)) :
    valid=true ∧ ∃ kept, kept.length=count.toNat ∧ Table l b kept ∧
      Meaning t kept (SATModel.rawClause words at_.toNat n.toNat) := by
  induction fuel generalizing a xs k j taut with
  | zero => simp [sat_read_clause.loop1] at run
  | succ f ih =>
    by_cases more : j<n
    · have hj : j.toNat<n.toNat := more
      have incr (v : UInt32) (small : v.toNat<n.toNat) : (v+1).toNat=v.toNat+1 :=
        Backtrack.addAddr _ _ (by change v.toNat+1<2^32; have := n.toNat_lt; omega)
      have next := incr j hj
      have advance := incr k (by omega)
      let x := inputWord words at_ j
      let v := x/2
      let tag := mark x
      let old := a.getD (l.seen_at+v).toNat 0
      have good : v<l.vars := input j more
      have room : k.toNat<cap l .scratch := by have := table.bound; change _<l.vars.toNat+1; omega
      have va := address table.layout .seen (i:=v) good
      change (l.seen_at+v).toNat=_ at va
      have ka := address table.layout .scratch (i:=k) room
      change (l.learnt_at+k).toNat=_ at ka
      have marker : old=get l a .seen (key x) := by dsimp only [old]; rw [va]
      have prefix_ : SATModel.rawClause words at_.toNat (j+1).toNat =
          SATModel.rawClause words at_.toNat j.toNat ++ [x] := by
        rw [next,raw_succ]; simp [x,inputWord,UInt32.toNat_add,Nat.mod_eq_of_lt (by omega : at_.toNat+j.toNat<2^32)]
      simp only [sat_read_clause.loop1,more,decide_true,Bool.and_self,if_true] at run
      simp only [show words.getD (at_+j).toNat 0=x from rfl,show x/2=v from rfl,
        show 1+x%2=tag from rfl,show a.getD (l.seen_at+v).toNat 0=old from rfl,good,decide_true,Bool.true_and] at run
      cases taut
      · by_cases fresh : old=0
        · simp only [Bool.not_false,if_true,beq_iff_eq,fresh,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
          have update := table.push x good (marker ▸ fresh)
          refine ih _ (xs++[x]) (k+1) (j+1) false update (by simp [len,advance]) (by omega) (by omega)
            (prefix_ ▸ meaning.keep) ?_
          simpa only [put,len,va,ka] using run
        · obtain ⟨y,hy,eq⟩ := table.source _ good (marker ▸ fresh)
          change key y=key x at eq
          have seen : old=mark y := by rw [marker,←eq]; exact (table.tracks _ hy).2
          simp only [Bool.not_false,if_true,beq_iff_eq,if_neg fresh] at run
          by_cases same : old=tag
          · have sameWord : y=x := same_word eq (seen.symm.trans same)
            simp only [bne_iff_ne,same,not_true_eq_false,ne_eq,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
            exact ih a xs k (j+1) false table len (by omega) (by omega) (prefix_ ▸ meaning.repeat (sameWord ▸ hy)) run
          · have diff : mark y≠mark x := fun e => same (seen.trans e)
            simp only [bne_iff_ne,if_pos same,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
            exact ih a xs k (j+1) true table len (by omega) (by omega) (prefix_ ▸ meaning.hit hy eq diff) run
      · simp only [Bool.not_true,Bool.false_eq_true,if_false,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at run
        exact ih a xs k (j+1) true table len (by omega) (by omega) (prefix_ ▸ meaning.more) run
    · simp [sat_read_clause.loop1,more] at run
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := run
      have eq := Nat.le_antisymm inside (UInt32.not_lt.mp more)
      exact ⟨rfl,xs,len,table,eq ▸ meaning⟩

-- Every nonzero seen cell still has a representative in the unread scratch
-- suffix. This characterizes exactly what cleanup needs for its final zeroes.
private def Pending (l : SatLayout) (a : Array UInt32) (xs : List UInt32) (j : Nat) : Prop :=
  ∀ v, v<l.vars.toNat → get l a .seen v≠0 →
    ∃ (i : Nat) (hi : i<xs.length), j≤i ∧ key xs[i]=v

private theorem clean {l xs k out stop} (size : xs.length=k.toNat) (bound : xs.length≤l.vars.toNat)
    (good : ∀ x∈xs, key x<l.vars.toNat) (fuel : Nat) (a : Array UInt32) (j : UInt32)
    (p : Layout l a) (stored : Stored l a xs) (todo : Pending l a xs j.toNat)
    (run : sat_read_clause.loop2 l a k j fuel=some (out,stop)) :
    SeenClear l out ∧ Stored l out xs := by
  induction fuel generalizing a j with
  | zero => simp [sat_read_clause.loop2] at run
  | succ f ih =>
    by_cases more : j<k
    · have hj : j.toNat<xs.length := size ▸ UInt32.lt_iff_toNat_lt.mp more
      let x := xs[j.toNat]
      have hv := good x (List.getElem_mem _)
      have room : ∀ i, i<xs.length → i<cap l .scratch := by intro i hi; change _<l.vars.toNat+1; omega
      have readAt := address p .scratch (i:=j) (room _ hj)
      have writeAt := address p .seen (i:=x/2) hv
      change (l.learnt_at+j).toNat=_ at readAt
      change (l.seen_at+x/2).toNat=_ at writeAt
      have read : a.getD (l.learnt_at+j).toNat 0=x := by rw [readAt]; exact stored _ hj
      let b := put l a .seen (key x) 0
      have map (v) (hv' : v<l.vars.toNat) : get l b .seen v=if v=key x then 0 else get l a .seen v := by
        dsimp only [b]; rw [write_read p rfl .seen .seen hv hv']; simp
      have same : Stored l b xs := by
        intro i hi; dsimp only [b]
        rw [write_read p rfl .seen .scratch hv (room _ hi)]
        simpa using stored _ hi
      have incr := Backtrack.addAddr j 1 (by change j.toNat+1<2^32; have := k.toNat_lt; omega)
      have rem : Pending l b xs (j+1).toNat := by
        intro v vGood notZero
        rw [map _ vGood] at notZero
        split at notZero
        · contradiction
        · rename_i ne
          obtain ⟨i,hi,lo,eq⟩ := todo _ vGood notZero
          have different : i ≠ j.toNat := by rintro rfl; exact ne eq.symm
          exact ⟨i,hi,by rw [incr,UInt32.toNat_one]; omega,eq⟩
      apply ih b (j+1) (p.of_size (by simp [b,put])) same rem
      simpa only [sat_read_clause.loop2,more,decide_true,if_true,read,writeAt,b,put] using run
    · simp [sat_read_clause.loop2,more] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨?_,stored⟩
      intro v hv; apply Classical.byContradiction; intro ne
      obtain ⟨i,hi,lo,_⟩ := todo _ hv ne
      have after : k.toNat≤j.toNat := UInt32.not_lt.mp more
      omega

/-- A retained clause contains each variable at most once and exactly the
original literal words as a set. A skipped nonmalformed clause holds under
every assignment. Both alternatives restore the complete seen table. -/
structure Normalized (l : SatLayout) (out input : Array UInt32) (at_ n k : UInt32) : Prop where
  clear : SeenClear l out
  unique : k≠SAT_NONE → ((SATModel.rawClause out l.learnt_at.toNat k.toNat).map
    (fun x => (x/2).toNat)).Nodup
  words : k≠SAT_NONE → ∀ x, x∈SATModel.rawClause out l.learnt_at.toNat k.toNat ↔
    x∈SATModel.rawClause input at_.toNat n.toNat
  satisfies : k≠SAT_NONE → ∀ a, RupCheck.SatisfiesClause a
    ((SATModel.rawClause out l.learnt_at.toNat k.toNat).map SATModel.literal) ↔
    RupCheck.SatisfiesClause a ((SATModel.rawClause input at_.toNat n.toNat).map SATModel.literal)
  skips : k=SAT_NONE ↔ Complementary (SATModel.rawClause input at_.toNat n.toNat)
  tautology : k=SAT_NONE → ∀ a, RupCheck.SatisfiesClause a ((SATModel.rawClause input at_.toNat n.toNat).map SATModel.literal)

theorem read_normalized {l m out words at_ n k fuel} (p : Layout l m) (clear : SeenClear l m)
    (nowrap : at_.toNat+n.toNat≤2^32) (run : sat_read_clause l m words at_ n fuel=some (k,out))
    (accepted : k≠SAT_NONE ∨ get l out .state 8≠SAT_MALFORMED) :
    Normalized l out words at_ n k := by
  have valid : ValidInput l words at_ n := by
    rcases accepted with kept|status
    · exact input_valid run kept
    · obtain ⟨_,_,_,_,v⟩ := nonmalformed_frame p run status; exact v
  have empty : Table l m [] :=
    ⟨p,by intro i hi; simp at hi,by simp,by simp,fun v hv marked => False.elim (marked (clear _ hv))⟩
  unfold sat_read_clause at run
  cases scanned : sat_read_clause.loop1 l m words at_ n 0 false true 0 fuel with
  | none => simp [scanned] at run
  | some result =>
    obtain ⟨a,count,taut,v,stop⟩ := result
    obtain ⟨rfl,xs,len,table,meaning⟩ := scan valid nowrap fuel m [] 0 0 false empty rfl (by simp) (by simp)
      (by simp [Meaning,SATModel.rawClause]) scanned
    cases cleaned : sat_read_clause.loop2 l a count 0 fuel with
    | none => simp [scanned,cleaned] at run
    | some result =>
      obtain ⟨b,j⟩ := result
      have todo : Pending l a xs 0 := by
        intro v hv taken
        obtain ⟨x,mem,eq⟩ := table.source _ hv taken
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
        exact ⟨i,hi,Nat.zero_le _,eq⟩
      obtain ⟨zero,stored⟩ := clean len table.bound (fun x hx => (table.tracks x hx).1)
        fuel a 0 table.layout table.stored todo cleaned
      have exactWords : SATModel.rawClause b l.learnt_at.toNat count.toNat=xs := len ▸ stored.raw
      have countReal : count≠SAT_NONE := by
        have limit := (p.limits .scratch).2
        change l.learnt_at.toNat+(l.vars.toNat+1)<2^32 at limit
        have := table.bound; intro eq; rw [eq] at len; change xs.length=4294967295 at len; omega
      cases taut <;> simp [scanned,cleaned] at run <;> obtain ⟨rfl,rfl⟩ := run
      · refine ⟨zero,fun _ => exactWords ▸ table.unique,fun _ => exactWords ▸ meaning,?_,?_,fun bad => (countReal bad).elim⟩
        · intro _ a; rw [exactWords]
          change Satisfied a xs ↔ Satisfied a (SATModel.rawClause words at_.toNat n.toNat)
          rw [sat_iff,sat_iff]
          exact exists_congr (fun x => and_congr_left (fun _ => meaning x))
        · refine ⟨fun bad => (countReal bad).elim,?_⟩
          rintro ⟨x,hx,y,hy,v,b⟩
          have vx := (table.tracks _ ((meaning x).mpr hx)).2
          have vy := (table.tracks _ ((meaning y).mpr hy)).2
          have ke : key x=key y := congrArg UInt32.toNat v
          rw [ke] at vx
          exact (b (congrArg (fun w : UInt32 => w%2) (same_word ke (vx.symm.trans vy)))).elim
      · exact ⟨zero,by simp,by simp,by simp,⟨fun _ => meaning,fun _ => rfl⟩,fun _ => Complementary.satisfies meaning⟩

end Oak.SATPropagation.WatchLoad
