import Oak.SATLoadState

/-! The initialization prefix of the extracted formula loader. -/
namespace Oak.SATPropagation.LoadInitialization

open Oak Backtrack

/-- Static bounds for the initialization sweeps and all flag writes. -/
structure Physical (l : SatLayout) (size : Nat) : Prop where
  assignReason : l.assign_at.toNat + l.vars.toNat ≤ l.reason_at.toNat
  reasonSeen : l.reason_at.toNat + (l.vars.toNat+1) ≤ l.seen_at.toNat
  seenHeap : l.seen_at.toNat + l.vars.toNat ≤ l.heap_at.toNat
  heapPos : l.heap_at.toNat + l.vars.toNat ≤ l.heap_pos_at.toNat
  posStarts : l.heap_pos_at.toNat + l.vars.toNat ≤ l.starts_at.toNat
  startsHeads : l.starts_at.toNat ≤ l.watch_head_at.toNat
  headsLearnt : l.watch_head_at.toNat + 2*(l.vars.toNat+1) ≤ l.learnt_at.toNat
  learntRemap : l.learnt_at.toNat ≤ l.remap_at.toNat
  remapRecord : l.remap_at.toNat ≤ l.record_at.toNat
  recordState : l.record_at.toNat + l.record_cap.toNat ≤ l.state_at.toNat
  stateEnd : l.state_at.toNat + 40 = l.total.toNat
  allocated : l.total.toNat ≤ size

set_option maxHeartbeats 1500000 in
theorem allocated {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout} {m : Array UInt32}
    (ok : CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : sat_layout vars clauses store record fuel = some l) (size : l.total.toNat ≤ m.size) : Physical l m.size := by
  have budget := (SolverAllocation.sat_admitted vars clauses store record fuel).mp ok
  have end_ := (regions budget made).2
  unfold SolverAllocation.satWords at budget
  simp only [sat_layout,Option.pure_def,Option.some.injEq] at made
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,end_,size⟩ <;> subst l
  all_goals simp (disch := omega) only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_ofNat,
    Nat.reducePow,Nat.mod_eq_of_lt]
  all_goals omega

abbrev length (words : Array UInt32) := words.size.toUInt32
def header (l : SatLayout) (words : Array UInt32) :=
  decide (length words ≥ LRAT_HEADER_WORDS) && (words.getD 0 0 == LRAT_MAGIC) && (words.getD 1 0 == l.vars)
def clauseCount (l : SatLayout) (words : Array UInt32) := if header l words then words.getD 2 0 else 0
def valid (l : SatLayout) (words : Array UInt32) :=
  header l words && (words.getD 4 0 == 0) &&
    ((if header l words then words.getD 3 0 else 0) == length words - LRAT_HEADER_WORDS)
def recording (l : SatLayout) (words : Array UInt32) := valid l words && decide (l.record_cap ≥ length words)

private def set (l : SatLayout) (m : Array UInt32) (k value : UInt32) :=
  m.setIfInBounds (l.state_at+k).toNat value
private def configured (l : SatLayout) (m : Array UInt32) (words : Array UInt32) (budget : UInt32) (quiet : Bool) :=
  let m := set l m ST_HEAP_LEN l.vars
  let m := set l m ST_ACTIVITY_INC 1024
  let m := set l m ST_CLAUSE_INC 1024
  let m := set l m ST_RESTART_LIMIT 100
  let m := set l m ST_PRINT (if quiet then 0 else 1)
  let m := set l m ST_RECORD_ON 0
  let scaled := SAT_CONFLICTS_PER_CLAUSE * clauseCount l words
  set l m ST_BUDGET (if budget != 0 then budget else if decide (scaled > SAT_DEFAULT_CONFLICTS) then scaled else SAT_DEFAULT_CONFLICTS)

private def copyRecord (l : SatLayout) (m words : Array UInt32) (fuel : Nat) : Option (Array UInt32) := do
  if recording l words then
    let (m,_) ← sat_load_formula_pass.loop7 l m words 0 (length words) fuel
    return set l (set l m ST_RECORD_USED (length words)) ST_RECORD_ON 1
  else return m

def prepare (l : SatLayout) (m words : Array UInt32) (budget : UInt32) (quiet : Bool) (fuel : Nat) :
    Option (Array UInt32) := do
  let (m,_) ← sat_load_formula_pass.loop1 l m 0 fuel
  let (m,_) ← sat_load_formula_pass.loop2 l m l.learnt_at fuel
  let (m,_) ← sat_load_formula_pass.loop3 l m l.state_at fuel
  let (m,_) ← sat_load_formula_pass.loop4 l m 0 (l.vars+1) fuel
  let (m,_) ← sat_load_formula_pass.loop5 l (set l m ST_PENDING SAT_NONE) 0 (l.vars+1) fuel
  let (m,_) ← sat_load_formula_pass.loop6 l m 0 fuel
  copyRecord l (configured l m words budget quiet) words fuel

private theorem afterCopy {α : Type} (l : SatLayout) (m words : Array UInt32) (i : UInt32) (fuel : Nat)
    (finish : Array UInt32 → Option α) :
    (if recording l words then (sat_load_formula_pass.loop7 l m words 0 (length words) fuel).bind
       (fun x => some (set l (set l x.1 ST_RECORD_USED (length words)) ST_RECORD_ON 1,x.2))
     else some (m,i)).bind (fun x => finish x.1) = (copyRecord l m words fuel).bind finish := by
  cases h : recording l words with
  | false => simp [copyRecord,h]
  | true =>
    cases r : sat_load_formula_pass.loop7 l m words 0 (length words) fuel with
    | none => simp [copyRecord,h,r]
    | some x => obtain ⟨_,_⟩ := x; simp [copyRecord,h,r]

set_option maxHeartbeats 600000 in
theorem split (l : SatLayout) (m words : Array UInt32) (budget : UInt32) (quiet : Bool) (fuel : Nat) :
    sat_load_formula_pass l m words budget quiet fuel = (do
      let seed ← prepare l m words budget quiet fuel
      let (out,ok,last,_) ← sat_load_formula_pass.loop8 l seed words (valid l words)
        (clauseCount l words) LRAT_HEADER_WORDS (length words) 0 fuel
      return (ok && (last == length words),out)) := by
  simp only [sat_load_formula_pass,prepare,sat_set,sat_conflicts,UInt32.reduceToNat,bind,Option.pure_def,
    Option.bind_some,Option.bind_assoc]
  iterate 6 (apply Option.bind_congr; rintro ⟨a,i⟩ _)
  exact afterCopy l (configured l a words budget quiet) words i fuel (fun seed => do
    let (out,ok,last,_) ← sat_load_formula_pass.loop8 l seed words (valid l words) (clauseCount l words)
      LRAT_HEADER_WORDS (length words) 0 fuel
    return (ok && (last == length words),out))

/-- A contiguous word sweep, shared by the six single-write loops. -/
private def fill (base stop : UInt32) (value : UInt32 → UInt32) (m : Array UInt32) (i : UInt32) :
    Nat → Option (Array UInt32 × UInt32)
  | 0 => none
  | f+1 => if i < stop then fill base stop value (m.setIfInBounds (base+i).toNat (value i)) (i+1) f else some (m,i)

private theorem inc {i stop : UInt32} (more : i < stop) : (i+1).toNat = i.toNat+1 := by
  have hi : i.toNat < stop.toNat := more
  exact addAddr i 1 (by change i.toNat+1 < 2^32; have := stop.toNat_lt; omega)

private structure Filled (m out : Array UInt32) (base low high : Nat) (value : UInt32 → UInt32) : Prop where
  size : out.size = m.size
  read : ∀ q, out.getD q 0 = if base+low ≤ q ∧ q < base+high then value (q-base).toUInt32 else m.getD q 0

private theorem fillEffect {base stop i last : UInt32} {value : UInt32 → UInt32} {m out : Array UInt32} {fuel}
    (bounded : base.toNat+stop.toNat ≤ m.size) (noWrap : base.toNat+stop.toNat ≤ 2^32) (index : i ≤ stop)
    (ran : fill base stop value m i fuel = some (out,last)) : Filled m out base.toNat i.toNat stop.toNat value := by
  induction fuel generalizing i m with
  | zero => simp [fill] at ran
  | succ f ih =>
    rw [fill] at ran
    split at ran
    · rename_i more
      have hi : i.toNat < stop.toNat := more
      have next := inc more
      have addr := addAddr base i (by omega)
      obtain ⟨sz,reads⟩ := ih (by simpa) (UInt32.le_iff_toNat_le.mpr (by omega)) ran
      refine ⟨sz.trans (by simp),fun q => ?_⟩
      rw [reads,next,addr,readWrite _ _ _ _ (by omega)]
      by_cases atI : q = base.toNat+i.toNat
      · subst q; simp [Nat.not_succ_le_self,hi]
      · split <;> split <;> simp_all <;> omega
    · rename_i done
      have eq := UInt32.le_antisymm index (UInt32.not_lt.mp done)
      subst stop
      obtain ⟨rfl,_⟩ := Option.some.inj ran
      exact ⟨rfl,fun _ => by rw [if_neg (by omega)]⟩

private theorem sweep1 (l : SatLayout) (m : Array UInt32) (i : UInt32)  (fuel : Nat) :
    sat_load_formula_pass.loop1 l m i fuel = fill 0 (l.starts_at) (fun _ => 0) m i fuel := by
  induction fuel generalizing i m with
  | zero => rfl
  | succ f ih => simp only [sat_load_formula_pass.loop1,fill,decide_eq_true_eq,UInt32.zero_add,Option.pure_def]; split <;> simp_all

private theorem sweep2 (l : SatLayout) (m : Array UInt32) (i : UInt32)  (fuel : Nat) :
    sat_load_formula_pass.loop2 l m i fuel = fill 0 (l.remap_at) (fun _ => 0) m i fuel := by
  induction fuel generalizing i m with
  | zero => rfl
  | succ f ih => simp only [sat_load_formula_pass.loop2,fill,decide_eq_true_eq,UInt32.zero_add,Option.pure_def]; split <;> simp_all

private theorem sweep3 (l : SatLayout) (m : Array UInt32) (i : UInt32)  (fuel : Nat) :
    sat_load_formula_pass.loop3 l m i fuel = fill 0 (l.total) (fun _ => 0) m i fuel := by
  induction fuel generalizing i m with
  | zero => rfl
  | succ f ih => simp only [sat_load_formula_pass.loop3,fill,decide_eq_true_eq,UInt32.zero_add,Option.pure_def]; split <;> simp_all

private theorem sweep4 (l : SatLayout) (m : Array UInt32) (i : UInt32) (v : UInt32) (fuel : Nat) :
    sat_load_formula_pass.loop4 l m i v fuel = fill l.watch_head_at (2*v) (fun _ => SAT_NONE) m i fuel := by
  induction fuel generalizing i m with
  | zero => rfl
  | succ f ih => simp only [sat_load_formula_pass.loop4,fill,decide_eq_true_eq,Option.pure_def]; split <;> simp_all

private theorem sweep5 (l : SatLayout) (m : Array UInt32) (i : UInt32) (v : UInt32) (fuel : Nat) :
    sat_load_formula_pass.loop5 l m i v fuel = fill l.reason_at (v) (fun _ => SAT_NONE) m i fuel := by
  induction fuel generalizing i m with
  | zero => rfl
  | succ f ih => simp only [sat_load_formula_pass.loop5,fill,decide_eq_true_eq,Option.pure_def]; split <;> simp_all

private theorem sweep7 (l : SatLayout) (m : Array UInt32) (i : UInt32) (words : Array UInt32) (copy : UInt32) (fuel : Nat) :
    sat_load_formula_pass.loop7 l m words i copy fuel = fill l.record_at (copy) (fun j => words.getD j.toNat 0) m i fuel := by
  induction fuel generalizing i m with
  | zero => rfl
  | succ f ih => simp only [sat_load_formula_pass.loop7,fill,decide_eq_true_eq,Option.pure_def]; split <;> simp_all

private theorem heapFrame {l m i fuel out last} (p : Physical l m.size)
    (run : sat_load_formula_pass.loop6 l m i fuel = some (out,last)) :
    out.size = m.size ∧ ∀ q, q < l.heap_at.toNat ∨ l.heap_pos_at.toNat+l.vars.toNat ≤ q →
      out.getD q 0 = m.getD q 0 := by
  induction fuel generalizing i m with
  | zero => simp [sat_load_formula_pass.loop6] at run
  | succ f ih =>
    rw [sat_load_formula_pass.loop6] at run
    split at run
    · rename_i inside
      have hi : i.toNat < l.vars.toNat := of_decide_eq_true inside
      have span := p.heapPos; have bound := p.posStarts; have top := l.starts_at.toNat_lt
      have a := addAddr l.heap_at i (by omega)
      have b := addAddr l.heap_pos_at i (by omega)
      obtain ⟨sz,stable⟩ := ih (by simpa using p) run
      refine ⟨by simpa using sz,fun q h => ?_⟩
      rw [stable _ h,readAway _ (by rw [b]; omega),readAway _ (by rw [a]; omega)]
    · obtain ⟨rfl,_⟩ := Option.some.inj run
      exact ⟨rfl,fun _ _ => rfl⟩

/-- Addresses read by the outer clause-loading loop before they are first
written. The record fields are also tracked up to the optional copy. -/
private abbrev Low (l : SatLayout) (q : Nat) :=
  (l.assign_at.toNat ≤ q ∧ q < l.assign_at.toNat+l.vars.toNat) ∨
  (l.seen_at.toNat ≤ q ∧ q < l.seen_at.toNat+l.vars.toNat)
private abbrev Head (l : SatLayout) (q : Nat) :=
  l.watch_head_at.toNat ≤ q ∧ q < l.watch_head_at.toNat+2*(l.vars.toNat+1)
private def trackedState (k : Nat) := k ∈ [0,1,2,3,4,5,8,26,27,38]
private def Tracked (l : SatLayout) (q : Nat) :=
  Low l q ∨ Head l q ∨ ∃ k, trackedState k ∧ q = l.state_at.toNat+k

private def initialWord (l : SatLayout) (q : Nat) :=
  if Head l q ∨ q = l.state_at.toNat+2 then SAT_NONE else 0

private theorem cfgRead {l m words budget quiet} (p : Physical l m.size) (q : Nat)
    (h : Tracked l q) : (configured l m words budget quiet).getD q 0 =
      if q = l.state_at.toNat+27 then 0 else m.getD q 0 := by
  have bounds := p.stateEnd; have lower := p.allocated; have top := l.total.toNat_lt
  have away (k : UInt32) (vk : k.toNat = 34 ∨ k.toNat = 9 ∨ k.toNat = 22 ∨ k.toNat = 10 ∨
      k.toNat = 29 ∨ k.toNat = 14) : (l.state_at+k).toNat ≠ q := by
    have offset := addAddr l.state_at k (by omega)
    have ar := p.assignReason; have rs := p.reasonSeen; have sh := p.seenHeap
    have hp := p.heapPos; have ps := p.posStarts; have before := p.startsHeads
    have heads := p.headsLearnt; have lm := p.learntRemap; have mr := p.remapRecord; have st := p.recordState
    rw [offset]; rcases h with hl | hh | ⟨j,hj,eq⟩
    · unfold Low at hl; omega
    · unfold Head at hh; omega
    · simp [trackedState] at hj; omega
  have last : (l.state_at+ST_RECORD_ON).toNat = l.state_at.toNat+27 :=
    addAddr _ _ (by change l.state_at.toNat+27 < 2^32; omega)
  unfold configured set
  rw [readAway _ (away _ (by decide)),last,readWrite _ _ _ _ (by simp; omega)]
  simp only [readAway _ (away ST_PRINT (by decide)),readAway _ (away ST_RESTART_LIMIT (by decide)),
    readAway _ (away ST_CLAUSE_INC (by decide)),readAway _ (away ST_ACTIVITY_INC (by decide)),
    readAway _ (away ST_HEAP_LEN (by decide))]

private structure Prepared (l : SatLayout) (before m : Array UInt32) : Prop where
  size : m.size = before.size
  cells : ∀ q, Tracked l q → m.getD q 0 = initialWord l q

private theorem beforeCopy {l m a b d e g z words budget quiet fuel i1 i2 i3 i4 i5 i6}
    (p : Physical l m.size)
    (r1 : sat_load_formula_pass.loop1 l m 0 fuel = some (a,i1))
    (r2 : sat_load_formula_pass.loop2 l a l.learnt_at fuel = some (b,i2))
    (r3 : sat_load_formula_pass.loop3 l b l.state_at fuel = some (d,i3))
    (r4 : sat_load_formula_pass.loop4 l d 0 (l.vars+1) fuel = some (e,i4))
    (r5 : sat_load_formula_pass.loop5 l (set l e ST_PENDING SAT_NONE) 0 (l.vars+1) fuel = some (g,i5))
    (r6 : sat_load_formula_pass.loop6 l g 0 fuel = some (z,i6)) :
    Prepared l m (configured l z words budget quiet) := by
  have ⟨ar,rs,sh,hp,ps,sw,wl,lm,mr,rt,te,allocated⟩ := p
  have top := l.total.toNat_lt
  have v : (l.vars+1).toNat = l.vars.toNat+1 := addAddr _ _ (by change l.vars.toNat+1 < 2^32; omega)
  have two : ((2:UInt32)*(l.vars+1)).toNat = 2*(l.vars.toNat+1) := by
    simp only [UInt32.toNat_mul,show (2:UInt32).toNat = 2 by rfl,v,Nat.mod_eq_of_lt (by omega : 2*(l.vars.toNat+1)<2^32)]
  rw [sweep1] at r1; rw [sweep2] at r2; rw [sweep3] at r3; rw [sweep4] at r4; rw [sweep5] at r5
  have h1 := fillEffect (by simp; omega) (by simp; omega) (by simp) r1
  have sa := h1.size
  have h2 := fillEffect (by simp; omega) (by simp; omega) (UInt32.le_iff_toNat_le.mpr lm) r2
  have sb := h2.size
  have h3 := fillEffect (by simp; omega) (by simp; omega) (UInt32.le_iff_toNat_le.mpr (by omega)) r3
  have sd := h3.size
  have h4 := fillEffect (by rw [two]; omega) (by rw [two]; omega) (by simp) r4
  have se := h4.size
  have h5 := fillEffect (by simp [set,v]; omega) (by rw [v]; omega) (by simp) r5
  have sg : g.size = e.size := by simpa [set] using h5.size
  have ⟨sz,h6⟩ := heapFrame (l := l) (m := g) (by rwa [sg,se,sd,sb,sa]) r6
  have finalSize : z.size = m.size := by omega
  refine ⟨by simp [configured,set,finalSize],?_⟩
  intro q track
  have safe : q < l.heap_at.toNat ∨ l.heap_pos_at.toNat+l.vars.toNat ≤ q := by
    rcases track with low | head | ⟨k,hk,eq⟩
    · unfold Low at low; omega
    · unfold Head at head; omega
    · omega
  have pending : (l.state_at+ST_PENDING).toNat = l.state_at.toNat+2 :=
    addAddr _ _ (by change l.state_at.toNat+2 < 2^32; omega)
  rw [cfgRead (finalSize ▸ p) q track,h6 _ safe,h5.read]
  simp only [set,pending,readWrite _ _ _ _ (by omega : l.state_at.toNat+2<e.size),
    h4.read,h3.read,h2.read,h1.read,v,two,UInt32.toNat_zero,Nat.zero_add,Nat.add_zero,initialWord]
  rcases track with low | head | ⟨k,hk,eq⟩
  · unfold Low at low; unfold Head
    simp (disch := omega) only [if_neg,if_pos]
  · unfold Head at *
    simp (disch := omega) only [if_neg,if_pos]
  · simp [trackedState] at hk
    unfold Head
    subst q
    by_cases pending : k = 2 <;> by_cases on : k = 27 <;>
      simp (disch := omega) only [if_neg,if_pos] <;> omega

/-- Observable seed for the clause loop. The record copy uses the low-32-bit
frame length computed by the extracted Oak program. -/
structure Seed (l : SatLayout) (initial m words : Array UInt32) : Prop where
  size : m.size = initial.size
  assign : ∀ i, i < l.vars.toNat → m.getD (l.assign_at.toNat+i) 0 = 0
  seen : ∀ i, i < l.vars.toNat → m.getD (l.seen_at.toNat+i) 0 = 0
  heads : ∀ f, f < WatchRebuild.headCount l → m.getD (l.watch_head_at.toNat+f) 0 = SAT_NONE
  zeroState : ∀ k ∈ ([0,1,3,4,5,8,38] : List Nat), m.getD (l.state_at.toNat+k) 0 = 0
  pending : Queue.word l m ST_PENDING = SAT_NONE
  recordOn : Queue.word l m ST_RECORD_ON = if recording l words then 1 else 0
  recordUsed : Queue.word l m ST_RECORD_USED = if recording l words then length words else 0
  copied : recording l words = true → ∀ i, i < (length words).toNat →
    m.getD (l.record_at.toNat+i) 0 = words.getD i 0

private def finalWord (l : SatLayout) (words : Array UInt32) (q : Nat) :=
  if q = l.state_at.toNat+27 ∧ recording l words = true then 1 else
  if q = l.state_at.toNat+26 ∧ recording l words = true then length words else initialWord l q

private theorem recorded {l a m out words fuel} (p : Physical l a.size) (initial : Prepared l a m)
    (ran : copyRecord l m words fuel = some out) :
    out.size = a.size ∧ (∀ q, Tracked l q → out.getD q 0 = finalWord l words q) ∧
      (recording l words = true → ∀ i, i < (length words).toNat →
        out.getD (l.record_at.toNat+i) 0 = words.getD i 0) := by
  have ⟨ar,rs,sh,hp,ps,sw,wl,lm,mr,rt,te,allocated⟩ := p
  have top := l.total.toNat_lt
  have size := initial.size
  by_cases enabled : recording l words = true
  · have cap : (length words).toNat ≤ l.record_cap.toNat := by
      exact UInt32.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp enabled).2)
    simp only [copyRecord,enabled,if_true,bind,Option.bind_eq_some_iff,Option.pure_def] at ran
    obtain ⟨⟨b,j⟩,run,back⟩ := ran
    obtain rfl := Option.some.inj back
    rw [sweep7] at run
    have written := fillEffect (by omega) (by omega) (by simp) run
    have bs := written.size
    have recOn := addAddr l.state_at ST_RECORD_ON (by change l.state_at.toNat+27 < 2^32; omega)
    have used := addAddr l.state_at ST_RECORD_USED (by change l.state_at.toNat+26 < 2^32; omega)
    change (l.state_at+ST_RECORD_ON).toNat = l.state_at.toNat+27 at recOn
    change (l.state_at+ST_RECORD_USED).toNat = l.state_at.toNat+26 at used
    refine ⟨by simp [set,bs,size],?_,?_⟩
    · intro q track
      have outside : ¬(l.record_at.toNat ≤ q ∧ q < l.record_at.toNat+(length words).toNat) := by
        rcases track with low | head | ⟨_,_,eq⟩
        · unfold Low at low; omega
        · unfold Head at head; omega
        · omega
      simp only [set,recOn,used,finalWord,enabled,and_true]
      rw [readWrite _ _ _ _ (by simp; omega),readWrite _ _ _ _ (by omega),written.read]
      simp only [UInt32.toNat_zero,Nat.add_zero,if_neg outside,initial.cells q track]
    · intro _ i hi
      have low : l.record_at.toNat+i < l.state_at.toNat := by omega
      simp only [set,recOn,used,readAway _ (by omega : l.state_at.toNat+27 ≠ l.record_at.toNat+i),
        readAway _ (by omega : l.state_at.toNat+26 ≠ l.record_at.toNat+i), written.read,UInt32.toNat_zero,Nat.add_zero]
      rw [if_pos (by omega)]
      simp [Nat.toUInt32,Nat.mod_eq_of_lt (by have := (length words).toNat_lt; omega : i < 2^32)]
  · have off : recording l words = false := Bool.eq_false_iff.mpr enabled
    simp only [copyRecord,off,Bool.false_eq_true,if_false,Option.pure_def,Option.some.injEq] at ran
    subst out
    exact ⟨size,fun q h => by simpa [finalWord,off] using initial.cells q h,fun h => (enabled h).elim⟩

theorem prepare_seed {l m words out budget quiet fuel} (p : Physical l m.size)
    (ran : prepare l m words budget quiet fuel = some out) : Seed l m out words := by
  unfold prepare at ran
  obtain ⟨⟨a,i⟩,r1,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨b,j⟩,r2,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨d,k⟩,r3,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨e,s⟩,r4,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨g,t⟩,r5,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨z,u⟩,r6,ran⟩ := Option.bind_eq_some_iff.mp ran
  have prior := beforeCopy (words := words) (budget := budget) (quiet := quiet) p r1 r2 r3 r4 r5 r6
  obtain ⟨size,read,copy⟩ := recorded p prior ran
  have ⟨ar,rs,sh,hp,ps,sw,wl,lm,mr,rt,te,allocated⟩ := p
  have top := l.total.toNat_lt
  have passive (q) (off : q ≠ l.state_at.toNat+27) (unused : q ≠ l.state_at.toNat+26) :
      finalWord l words q = initialWord l q := by simp [finalWord,off,unused]
  have low (q) (hl : Low l q) : out.getD q 0 = 0 := by
    rw [read q (.inl hl)]
    unfold Low at hl
    have bound : q < l.watch_head_at.toNat ∧ q < l.state_at.toNat := by omega
    rw [passive q (by omega) (by omega),initialWord,if_neg (by unfold Head; omega)]
  have cell (k) (valid : trackedState k) := read _ (.inr (.inr ⟨k,valid,rfl⟩))
  have stateHigh (k : Nat) : ¬ Head l (l.state_at.toNat+k) := by unfold Head; omega
  refine ⟨size,fun i hi => low _ (.inl ⟨by omega,by omega⟩),fun i hi => low _ (.inr ⟨by omega,by omega⟩),?_,?_,?_,?_,?_,copy⟩
  · intro f hf
    have h : Head l (l.watch_head_at.toNat+f) := ⟨by omega,by unfold WatchRebuild.headCount at hf; omega⟩
    have addr : l.watch_head_at.toNat+f < l.state_at.toNat := by unfold Head at h; omega
    rw [read _ (.inr (.inl h)),passive _ (by omega) (by omega),initialWord,if_pos (.inl h)]
  · intro k hk
    simp at hk
    have tracked : trackedState k := by simp [trackedState]; omega
    rw [cell k tracked,passive _ (by omega) (by omega),initialWord,if_neg (by have := stateHigh k; omega)]
  · have addr : (l.state_at+ST_PENDING).toNat = l.state_at.toNat+2 := addAddr _ _ (by change l.state_at.toNat+2 < _; omega)
    rw [Queue.word,addr,cell 2 (by simp [trackedState]),passive _ (by omega) (by omega),initialWord,if_pos (.inr rfl)]
  · have addr : (l.state_at+ST_RECORD_ON).toNat = l.state_at.toNat+27 := addAddr _ _ (by change l.state_at.toNat+27 < _; omega)
    rw [Queue.word,addr,cell 27 (by simp [trackedState])]
    simp [finalWord,initialWord,stateHigh]
  · have addr : (l.state_at+ST_RECORD_USED).toNat = l.state_at.toNat+26 := addAddr _ _ (by change l.state_at.toNat+26 < _; omega)
    rw [Queue.word,addr,cell 26 (by simp [trackedState])]
    simp [finalWord,initialWord,stateHigh]

private theorem rejected {l m words count at_ end_ c fuel out ok last final}
    (ran : sat_load_formula_pass.loop8 l m words false count at_ end_ c fuel = some (out,ok,last,final)) :
    ok = false := by
  cases fuel with
  | zero => simp [sat_load_formula_pass.loop8] at ran
  | succ f =>
    simp only [sat_load_formula_pass.loop8,Bool.and_false,Bool.false_eq_true,if_false,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ran
    exact ran.2.1.symm

/-- Any accepted production execution reached the real row loop from the
initialized seed. The successful final word cursor equals the frame length. -/
theorem accepted {l m words budget quiet fuel out} (p : Physical l m.size)
    (ran : sat_load_formula_pass l m words budget quiet fuel = some (true,out)) :
    valid l words = true ∧ ∃ seed c, Seed l m seed words ∧
      sat_load_formula_pass.loop8 l seed words true (words.getD 2 0) LRAT_HEADER_WORDS (length words) 0 fuel =
        some (out,true,length words,c) := by
  rw [split] at ran
  obtain ⟨seed,prep,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨result,ok,last,c⟩,rows,back⟩ := Option.bind_eq_some_iff.mp rest
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at back
  obtain ⟨⟨rfl,atEnd⟩,rfl⟩ := back
  have frame : valid l words = true := by
    cases test : valid l words with
    | true => rfl
    | false => rw [test] at rows; exact Bool.noConfusion (rejected rows)
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp frame).1).1
  refine ⟨frame,seed,c,prepare_seed p prep,?_⟩
  simpa only [frame,clauseCount,first,if_true,atEnd] using rows

/-- The empty active prefix gives the complete initial row, watch, cache,
cursor and trail invariants. Its physical forest is empty because the actual
head words were cleared, even if every next and blocker cell contains junk. -/
theorem Seed.loaderState {l initial m words} (seed : Seed l initial m words)
    (layout : ActiveDB.Layout l m) (storage : PropagationTrail.Storage l m.size)
    (loadLayout : WatchLoad.Layout l m) : WatchLoad.LoaderState l m := by
  have clauses : ActiveDB.count l m = 0 := by
    have zero := seed.zeroState 0 (by decide)
    simpa only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,Nat.add_zero,UInt32.toNat_zero] using congrArg UInt32.toNat zero
  have noRow (c : UInt32) : ¬ c.toNat < ActiveDB.count l m := by rw [clauses]; omega
  have noNode (n : UInt32) : ¬ WatchCache.Watched l m n := fun hw => noRow _ hw.1
  have db : ActiveDB.RepresentedDB l m :=
    ⟨by rw [clauses]; omega,fun c hc => (noRow c hc).elim,fun c _ hc => (noRow c hc).elim⟩
  have heads : WatchInstallLists.State l m (fun _ => False) (fun _ => []) :=
    WatchInstallLists.State.empty (fun f h => seed.heads f.toNat h)
  have forest := heads.congr (installed' := WatchCache.Watched l m)
    (fun n => ⟨False.elim, noNode n⟩) (lists' := fun _ => []) (fun _ _ => rfl)
  have rows : WatchReachability.Rows l m :=
    ⟨db,fun c hc => (noRow c hc).elim,fun c hc => (noRow c hc).elim⟩
  have installed : WatchReachability.Installed l m :=
    ⟨rows,⟨_,forest⟩,fun n w => (noNode n w).elim,fun c hc => (noRow c hc).elim⟩
  have trail : SATEnqueue.trailCount l m = 0 := seed.zeroState 3 (by decide)
  have used : WatchLoad.used l m = 0 := seed.zeroState 1 (by decide)
  exact ⟨⟨layout,storage,PropagationTrail.Coherent.empty trail,installed⟩,loadLayout,
    fun c hc => (noRow c hc).elim,by rw [used]; exact Nat.zero_le _,
    fun v hv => by change (m.getD (l.assign_at.toNat+v) 0).toNat ≤ 2; rw [seed.assign v hv]; decide,
    fun c hc => (noRow c hc).elim,seed.zeroState 4 (by decide),fun _ d _ hc => (noRow d hc).elim⟩

/-- The public loader constructor and its own allocation-word budget supply
all static premises of the physical row loop reached by an accepted call. -/
theorem accepted_state {vars clauses store record : UInt32} {allocationFuel : Nat} {l initial words budget quiet fuel out}
    (admitted : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (ran : sat_load_formula_pass l initial words budget quiet fuel = some (true,out)) :
    valid l words = true ∧ ∃ m c, Seed l initial m words ∧ WatchLoad.LoaderState l m ∧
      sat_load_formula_pass.loop8 l m words true (words.getD 2 0) LRAT_HEADER_WORDS (length words) 0 fuel =
        some (out,true,length words,c) := by
  obtain ⟨ok,m,c,seed,rows⟩ := accepted (allocated admitted made room) ran
  have fits : l.total.toNat ≤ m.size := seed.size ▸ room
  exact ⟨ok,m,c,seed,seed.loaderState (ActiveDB.allocated _ admitted made fits)
    (PropagationTrail.allocated _ admitted made fits) (WatchLoad.allocated _ admitted made fits),rows⟩

end Oak.SATPropagation.LoadInitialization
