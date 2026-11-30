import Oak.SATPropagationExtracted
import Oak.SATModelExtracted

namespace Oak.SATEnqueue

open Oak.SATPropagation

abbrev varIndex (lit : UInt32) := lit.toNat / 2
abbrev assignSlot (l : SatLayout) (lit : UInt32) := l.assign_at.toNat + varIndex lit
abbrev signedSlot (l : SatLayout) (lit : UInt32) := l.literal_state_at.toNat + lit.toNat
abbrev levelSlot (l : SatLayout) (lit : UInt32) := l.level_at.toNat + varIndex lit
abbrev reasonSlot (l : SatLayout) (lit : UInt32) := l.reason_at.toNat + varIndex lit
abbrev trailSlot (l : SatLayout) (i : Nat) := l.trail_at.toNat + i
abbrev countSlot (l : SatLayout) := l.state_at.toNat + ST_TRAIL_LEN.toNat
abbrev decisionSlot (l : SatLayout) := l.state_at.toNat + ST_LEVEL.toNat
abbrev trailCount (l : SatLayout) (m : Array UInt32) := m.getD (countSlot l) 0

def assignedValue (lit : UInt32) : UInt32 := if lit.toNat % 2 = 0 then 1 else 2

/-- The polarity code stored by enqueue makes the literal true according to
the independently extracted production model checker. -/
theorem literal_true (lit : UInt32) (fuel : Nat) :
    sat_lit_true lit fuel = some (assignedValue lit) ∧
    Oak.SATModel.sat_model_literal lit (assignedValue lit) fuel = some true := by
  have low : (lit &&& 1).toNat = lit.toNat % 2 := by simp [UInt32.toNat_and]
  have rem : (lit % 2).toNat = lit.toNat % 2 := by rw [UInt32.toNat_mod]; rfl
  have bit : lit.toNat % 2 = 0 ∨ lit.toNat % 2 = 1 := by omega
  rcases bit with h | h
  · have b : lit &&& 1 = 0 := UInt32.toNat_inj.mp (low.trans h)
    have m : lit % 2 = 0 := UInt32.toNat_inj.mp (rem.trans h)
    simp [sat_lit_true, assignedValue, Oak.SATModel.sat_model_literal, b, h, m]
  · have b : lit &&& 1 = 1 := UInt32.toNat_inj.mp (low.trans h)
    have m : lit % 2 = 1 := UInt32.toNat_inj.mp (rem.trans h)
    simp [sat_lit_true, assignedValue, Oak.SATModel.sat_model_literal, b, h, m]

/-- The four live variable-sized regions fit before the state and do not
overlap. Bounding the greatest state address in both Nat and UInt32 makes
every access concrete. A free trail slot also ensures the increment fits. -/
structure Ready (l : SatLayout) (mem : Array UInt32) (lit : UInt32) : Prop where
  variableValid : varIndex lit < l.vars.toNat
  trailRoom : (trailCount l mem).toNat < l.vars.toNat
  assignBeforeLevel : l.assign_at.toNat + l.vars.toNat ≤ l.level_at.toNat
  levelBeforeReason : l.level_at.toNat + l.vars.toNat ≤ l.reason_at.toNat
  reasonBeforeTrail : l.reason_at.toNat + l.vars.toNat ≤ l.trail_at.toNat
  trailBeforeState : l.trail_at.toNat + l.vars.toNat ≤ l.state_at.toNat
  stateInBounds : decisionSlot l < mem.size
  stateNoWrap : decisionSlot l < 2 ^ 32
  trailBeforeSigned : l.trail_at.toNat + l.vars.toNat ≤ l.literal_state_at.toNat
  signedBeforeState : l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.state_at.toNat

/-- An enqueue unconditionally overwrites the three variable fields and
appends one literal. Freshness is a caller invariant. -/
structure Enqueued (l : SatLayout) (before after : Array UInt32) (lit reason : UInt32) : Prop where
  size : after.size = before.size
  assignment : after.getD (assignSlot l lit) 0 = assignedValue lit
  level : after.getD (levelSlot l lit) 0 = before.getD (decisionSlot l) 0
  reasonWord : after.getD (reasonSlot l lit) 0 = reason
  appended : after.getD (trailSlot l (trailCount l before).toNat) 0 = lit
  count : (trailCount l after).toNat = (trailCount l before).toNat + 1
  currentLevel : after.getD (decisionSlot l) 0 = before.getD (decisionSlot l) 0
  priorTrail : ∀ j, j < (trailCount l before).toNat →
    after.getD (trailSlot l j) 0 = before.getD (trailSlot l j) 0
  frame : ∀ k, k ≠ assignSlot l lit → k ≠ levelSlot l lit → k ≠ reasonSlot l lit →
    k ≠ trailSlot l (trailCount l before).toNat → k ≠ countSlot l →
    k ≠ signedSlot l lit → k ≠ signedSlot l (lit ^^^ 1) →
    after[k]? = before[k]?
  signedTrue : after.getD (signedSlot l lit) 0 = 1
  signedFalse : after.getD (signedSlot l (lit ^^^ 1)) 0 = 2

private theorem addAddr (base off : UInt32) (fits : base.toNat + off.toNat < 2 ^ 32) :
    (base + off).toNat = base.toNat + off.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt fits]

private theorem readWrite (m : Array UInt32) (i k : Nat) (v : UInt32) (room : i < m.size) :
    (m.setIfInBounds i v).getD k 0 = if k = i then v else m.getD k 0 := by
  by_cases same : k = i
  · subst k; simp [room, Array.getD_eq_getD_getElem?]
  · simp [same, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm same)]

theorem enqueue (l : SatLayout) (mem : Array UInt32) (lit reason : UInt32) (fuel : Nat)
    (ready : Ready l mem lit) :
    ∃ out, sat_enqueue l mem lit reason fuel = some ((), out) ∧ Enqueued l mem out lit reason := by
  obtain ⟨variableValid, trailRoom, al, lr, rt, ts, stateInBounds, stateNoWrap, trailSigned, signedState⟩ := ready
  let a := assignSlot l lit
  let b := levelSlot l lit
  let c := reasonSlot l lit
  let count := countSlot l
  let current := decisionSlot l
  let f := signedSlot l lit
  let g := signedSlot l (lit ^^^ 1)
  let n := trailCount l mem
  let t := trailSlot l n.toNat
  have vc : (lit / 2).toNat = varIndex lit := by rw [UInt32.toNat_div]; rfl
  have hab : a < b := by change l.assign_at.toNat + varIndex lit < l.level_at.toNat + varIndex lit; omega
  have hbc : b < c := by change l.level_at.toNat + varIndex lit < l.reason_at.toNat + varIndex lit; omega
  have hct : c < l.trail_at.toNat := by change l.reason_at.toNat + varIndex lit < l.trail_at.toNat; omega
  have hstart : l.trail_at.toNat ≤ t := Nat.le_add_right _ _
  have hts : t < count := by
    change l.trail_at.toNat + (trailCount l mem).toNat < l.state_at.toNat + 3
    omega
  have hcd : count < current := by change l.state_at.toNat + 3 < l.state_at.toNat + 5; omega
  change current < mem.size at stateInBounds
  change current < 2 ^ 32 at stateNoWrap
  have oppVar : (lit ^^^ 1).toNat / 2 = lit.toNat / 2 := by
    rw [UInt32.toNat_xor,UInt32.toNat_one]
    change (lit.toNat ^^^ 1) / 2^1 = lit.toNat / 2^1
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
    simp [Nat.shiftRight_eq_div_pow]
  change lit.toNat / 2 < l.vars.toNat at variableValid
  have ff : l.trail_at.toNat + l.vars.toNat ≤ f ∧ f < l.state_at.toNat := by
    dsimp [f,signedSlot]; omega
  have gg : l.trail_at.toNat + l.vars.toNat ≤ g ∧ g < l.state_at.toNat := by
    dsimp [g,signedSlot]; omega
  have countAbove : l.state_at.toNat ≤ count := Nat.le_add_right _ _
  have trailBound : t < l.trail_at.toNat + l.vars.toNat := Nat.add_lt_add_left trailRoom _
  obtain ⟨flo,fhi⟩ := ff
  obtain ⟨glo,ghi⟩ := gg
  have df : f ≠ g := by
    dsimp [f,g,signedSlot]; intro h
    have eq : lit = lit ^^^ 1 := UInt32.toNat_inj.mp (by omega)
    have ne : lit ≠ lit ^^^ 1 := by
      intro h
      have e := congrArg (fun y => lit ^^^ y) h
      simp [← UInt32.xor_assoc] at e
    exact ne eq
  have addF : (l.literal_state_at + lit).toNat = f := addAddr _ _ (by change f < 2^32; omega)
  have addG : (l.literal_state_at + (lit ^^^ 1)).toNat = g := addAddr _ _ (by change g < 2^32; omega)
  have varAddress (base : UInt32) (fits : base.toNat + varIndex lit < 2 ^ 32) :
      (base + lit / 2).toNat = base.toNat + varIndex lit := by
    rw [addAddr _ _ (by simpa only [vc] using fits), vc]
  have addrA : (l.assign_at + lit / 2).toNat = a := varAddress _ (by change a < 2 ^ 32; omega)
  have addrB : (l.level_at + lit / 2).toNat = b := varAddress _ (by change b < 2 ^ 32; omega)
  have addrC : (l.reason_at + lit / 2).toNat = c := varAddress _ (by change c < 2 ^ 32; omega)
  have addrT : (l.trail_at + n).toNat = t := addAddr _ _ (by change t < 2 ^ 32; omega)
  have addrCount : (l.state_at + ST_TRAIL_LEN).toNat = count := addAddr _ _ (by change count < 2 ^ 32; omega)
  have addrCurrent : (l.state_at + ST_LEVEL).toNat = current := addAddr _ _ stateNoWrap
  have next : (n + 1).toNat = n.toNat + 1 := by
    apply addAddr
    have cap := l.vars.toNat_lt
    change n.toNat + 1 < 2 ^ 32
    change n.toNat < l.vars.toNat at trailRoom
    omega
  let assigned := mem.setIfInBounds a (assignedValue lit)
  let cached := (assigned.setIfInBounds f 1).setIfInBounds g 2
  have cachedRead (k : Nat) : cached.getD k 0 =
      if k = g then 2 else if k = f then 1 else assigned.getD k 0 := by
    unfold cached
    rw [readWrite _ _ _ _ (by simp [assigned];omega),readWrite _ _ _ _ (by simp [assigned];omega)]
  let leveled := cached.setIfInBounds b (mem.getD current 0)
  let reasoned := leveled.setIfInBounds c reason
  let appended := reasoned.setIfInBounds t lit
  let out := appended.setIfInBounds count (n + 1)
  have writes (k : Nat) :
      assigned.getD k 0 = (if k = a then assignedValue lit else mem.getD k 0) ∧
      leveled.getD k 0 = (if k = b then mem.getD current 0 else cached.getD k 0) ∧
      reasoned.getD k 0 = (if k = c then reason else leveled.getD k 0) ∧
      appended.getD k 0 = (if k = t then lit else reasoned.getD k 0) ∧
      out.getD k 0 = (if k = count then n + 1 else appended.getD k 0) := by
    have sa : a < mem.size := by omega
    have sb : b < cached.size := by simpa [cached, assigned] using (show b < mem.size by omega)
    have sc : c < leveled.size := by simpa [leveled, cached, assigned] using (show c < mem.size by omega)
    have st : t < reasoned.size := by simpa [reasoned, leveled, cached, assigned] using (show t < mem.size by omega)
    have sn : count < appended.size := by simpa [appended, reasoned, leveled, cached, assigned] using (show count < mem.size by omega)
    exact ⟨readWrite _ _ _ _ sa, readWrite _ _ _ _ sb, readWrite _ _ _ _ sc,
      readWrite _ _ _ _ st, readWrite _ _ _ _ sn⟩
  have levelUnchanged : cached.getD current 0 = mem.getD current 0 := by
    rw [cachedRead,if_neg (by omega),if_neg (by omega),(writes current).1, if_neg (by omega)]
  have countUnchanged : reasoned.getD count 0 = n := by
    obtain ⟨readAssign, readLevel, readReason, _⟩ := writes count
    rw [readReason, if_neg (by omega), readLevel, if_neg (by omega), cachedRead,if_neg (by omega),if_neg (by omega),readAssign, if_neg (by omega)]
  refine ⟨out, ?_, ?_⟩
  · simp only [sat_enqueue, sat_state, sat_set, (literal_true lit fuel).1, Option.pure_def,
      bind, Option.bind, addrA, addF, addG, addrB, addrC, addrCount, addrCurrent]
    simp only [show mem.setIfInBounds a (assignedValue lit) = assigned by rfl,show (assigned.setIfInBounds f 1).setIfInBounds g 2 = cached by rfl,levelUnchanged,
      show cached.setIfInBounds b (mem.getD current 0) = leveled by rfl,
      show leveled.setIfInBounds c reason = reasoned by rfl, countUnchanged, addrT]
    rfl
  · have contents (k : Nat) : out.getD k 0 = if k = count then n + 1 else if k = t then lit else
        if k = c then reason else if k = b then mem.getD current 0 else if k = g then 2 else if k = f then 1 else if k = a then assignedValue lit else mem.getD k 0 := by
      obtain ⟨s1, s2, s3, s4, s5⟩ := writes k
      rw [s5, s4, s3, s2, cachedRead, s1]
    refine ⟨by simp [out, appended, reasoned, leveled, cached, assigned], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change out.getD a 0 = assignedValue lit
      simp (disch := omega) only [contents, if_neg, if_true]
    · change out.getD b 0 = mem.getD current 0
      simp (disch := omega) only [contents, if_neg, if_true]
    · change out.getD c 0 = reason
      simp (disch := omega) only [contents, if_neg, if_true]
    · change out.getD t 0 = lit
      simp (disch := omega) only [contents, if_neg, if_true]
    · change (out.getD count 0).toNat = n.toNat + 1; rw [contents, if_pos rfl, next]
    · change out.getD current 0 = mem.getD current 0
      simp (disch := omega) only [contents, if_neg]
    · intro j hj
      change j < n.toNat at hj
      have lo : l.trail_at.toNat ≤ trailSlot l j := Nat.le_add_right _ _
      have hi : trailSlot l j < t := Nat.add_lt_add_left hj _
      simp (disch := omega) only [contents, if_neg]
    · intro k ka kb kc kt kn kf kg
      change k ≠ a at ka
      change k ≠ b at kb
      change k ≠ c at kc
      change k ≠ t at kt
      change k ≠ count at kn
      change k ≠ f at kf
      change k ≠ g at kg
      simp only [out, appended, reasoned, leveled, cached, assigned, Array.getElem?_setIfInBounds_ne (Ne.symm kg),Array.getElem?_setIfInBounds_ne (Ne.symm kf), Array.getElem?_setIfInBounds_ne (Ne.symm kn),
        Array.getElem?_setIfInBounds_ne (Ne.symm kt), Array.getElem?_setIfInBounds_ne (Ne.symm kc),
        Array.getElem?_setIfInBounds_ne (Ne.symm kb), Array.getElem?_setIfInBounds_ne (Ne.symm ka)]
    · change out.getD f 0 = 1
      simp (disch := omega) only [contents,if_neg,if_true]
    · change out.getD g 0 = 2
      simp (disch := omega) only [contents,if_neg,if_true]

/-- Obtain the postcondition for the state returned by a propagation step. -/
theorem of_run {l : SatLayout} {before out : Array UInt32} {lit reason : UInt32} {fuel : Nat}
    (ready : Ready l before lit) (run : sat_enqueue l before lit reason fuel = some ((), out)) :
    Enqueued l before out lit reason := by
  obtain ⟨m, executed, step⟩ := enqueue l before lit reason fuel ready
  rw [run] at executed
  have same : out = m := by simpa using executed
  exact same ▸ step

def trail (l : SatLayout) (mem : Array UInt32) : List UInt32 :=
  (List.range (trailCount l mem).toNat).map (fun i => mem.getD (trailSlot l i) 0)

/-- The live trail is the previous list followed by exactly this literal. -/
theorem trail_append {l : SatLayout} {before after : Array UInt32} {lit reason : UInt32}
    (step : Enqueued l before after lit reason) : trail l after = trail l before ++ [lit] := by
  unfold trail
  rw [step.count, List.range_succ, List.map_append]
  have same := List.map_congr_left (fun k (h : k ∈ List.range (trailCount l before).toNat) =>
    step.priorTrail k (List.mem_range.mp h))
  simp only [same, List.map_cons, List.map_nil, step.appended]

/-- Callers preserving a duplicate-free trail must enqueue a fresh variable.
The enqueue primitive itself requires no such assumption to describe its writes. -/
theorem distinct_variables {l : SatLayout} {before after : Array UInt32} {lit reason : UInt32}
    (step : Enqueued l before after lit reason) (distinct : ((trail l before).map varIndex).Nodup)
    (fresh : varIndex lit ∉ (trail l before).map varIndex) :
    ((trail l after).map varIndex).Nodup := by
  rw [trail_append step, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
  refine ⟨distinct, by simp, ?_⟩
  intro a ha b hb
  have same : b = varIndex lit := by simpa using hb
  exact fun e => fresh (same ▸ (e ▸ ha))

end Oak.SATEnqueue
