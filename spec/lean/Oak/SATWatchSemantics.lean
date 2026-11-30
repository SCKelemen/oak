import Oak.SATWatchVisit
import Oak.SATModelSoundness

/-! The semantic reason and conflict reported at a single production watch visit.
Clause and assignment decoding uses ordinary natural-number addresses. Only
assignment words occurring in the visited clause must be unassigned or Boolean. -/

namespace Oak.SATPropagation.WatchVisit

open WatchSearch
open Oak

namespace Semantics

/-- Natural address of an assignment entry. A zero code leaves the variable free. -/
def value (l : SatLayout) (m : Array UInt32) (v : Nat) := m.getD (l.assign_at.toNat + v) 0

/-- A Boolean completion agrees with false (1) and true (2) in live assignment
slots. Other codes impose no choice, including eliminated variables. -/
def Extends (l : SatLayout) (m : Array UInt32) (a : RupCheck.Assignment) : Prop :=
  ∀ v, v < l.vars.toNat → (value l m v = 1 → a v = false) ∧ (value l m v = 2 → a v = true)

theorem extension_exists (l : SatLayout) (m : Array UInt32) : ∃ a, Extends l m a := by
  refine ⟨fun v => value l m v == 2, ?_⟩
  intro v _
  constructor <;> intro h <;> simp [h]

/-- Independent decoding of the clause with this physical clause index. -/
def clauseAt (l : SatLayout) (m : Array UInt32) (c : UInt32) : RupCheck.Clause :=
  let start := m.getD (l.starts_at.toNat + c.toNat) 0
  let width := m.getD (l.lengths_at.toNat + c.toNat) 0
  (SATModel.rawClause m (l.store_at.toNat + start.toNat) width.toNat).map SATModel.literal

/-- A half-open span fits both the arena and the address space without wrap. -/
def Fits (m : Array UInt32) (base : UInt32) (len : Nat) : Prop :=
  base.toNat + len ≤ m.size ∧ base.toNat + len ≤ 2 ^ 32

structure Physical (l : SatLayout) (m : Array UInt32) (node : UInt32) (circular : Bool) : Prop where
  nodeTable : node.toNat < 2 * l.clause_cap.toNat
  starts : Fits m l.starts_at l.clause_cap.toNat
  lengths : Fits m l.lengths_at l.clause_cap.toNat
  store : Fits m l.store_at l.store_cap.toNat
  assignments : Fits m l.assign_at l.vars.toNat
  next : Fits m l.watch_next_at (2 * l.clause_cap.toNat)
  blockers : Fits m l.watch_block_at (2 * l.clause_cap.toNat)
  cursor : circular = true → Fits m l.remap_at l.clause_cap.toNat

/-- The watch describes its two actual slots and a real stored clause. Codes
outside 0, 1 and 2 are excluded only for variables of this live clause. -/
structure Represented (l : SatLayout) (m : Array UInt32) (w : Watch) (f : UInt32) : Prop where
  stored : w.start.toNat + w.width.toNat ≤ l.store_cap.toNat
  trigger : literal l m w.start w.slot = f
  cached : literal l m w.start (1 - w.slot) = w.other
  active : ∀ i : UInt32, i < w.width →
    let v := SATEnqueue.varIndex (literal l m w.start i)
    v < l.vars.toNat ∧ (value l m v).toNat ≤ 2
  signed : SignedLookup.Coherent l m

private theorem addr {m : Array UInt32} {base off : UInt32} {len : Nat} (span : Fits m base len)
    (index : off.toNat < len) : (base + off).toNat = base.toNat + off.toNat := by
  have := span.2
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem sh (word : UInt32) : (word >>> (1 : UInt32)).toNat = SATEnqueue.varIndex word := by
  simp [SATEnqueue.varIndex, Nat.shiftRight_eq_div_pow]

private theorem clauseBound {l : SatLayout} {m : Array UInt32} {node : UInt32} {circ : Bool}
    (p : Physical l m node circ) : (node >>> (1 : UInt32)).toNat < l.clause_cap.toNat := by
  have := p.nodeTable
  rw [sh]; unfold SATEnqueue.varIndex; omega

private theorem tableWord {m : Array UInt32} {base i : UInt32} {count : Nat}
    (span : Fits m base count) (inside : i.toNat < count) :
    m[base.toNat + i.toNat]? = some (m.getD (base + i).toNat 0) := by
  have fits := span.1
  rw [addr span inside]
  simp [Array.getD_eq_getD_getElem?, show base.toNat + i.toNat < m.size by omega]

/-- Every descriptor, node and optional cursor read used by the visit comes
from an existing physical table entry at the ordinary natural address. -/
theorem watch_words {l : SatLayout} {m : Array UInt32} {node : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (read : readWatch l m circ node = w) :
    m[l.starts_at.toNat + w.clause.toNat]? = some w.start ∧
    m[l.lengths_at.toNat + w.clause.toNat]? = some w.width ∧
    m[l.watch_next_at.toNat + node.toNat]? = some w.next ∧
    m[l.watch_block_at.toNat + node.toNat]? = some w.other ∧
    (if circ then m[l.remap_at.toNat + w.clause.toNat]? = some w.cursor else w.cursor = 2) := by
  subst w
  have c := clauseBound p
  refine ⟨tableWord p.starts c, tableWord p.lengths c, tableWord p.next p.nodeTable,
    tableWord p.blockers p.nodeTable, ?_⟩
  cases circ with
  | false => rfl
  | true => exact tableWord (p.cursor rfl) c

private theorem storeAddr {l : SatLayout} {m : Array UInt32} {node : UInt32} {circ : Bool} {w : Watch} {f i : UInt32}
    (p : Physical l m node circ) (r : Represented l m w f) (hi : i < w.width) :
    (l.store_at + w.start + i).toNat = l.store_at.toNat + w.start.toNat + i.toNat := by
  have bound := p.store.2
  have stored := r.stored
  have inside := UInt32.lt_iff_toNat_lt.mp hi
  have base := addr p.store (off := w.start) (by omega)
  rw [UInt32.toNat_add, base, Nat.mod_eq_of_lt (by omega)]

private theorem assignment_read {l : SatLayout} {m : Array UInt32} {node word : UInt32} {circ : Bool}
    (p : Physical l m node circ) (valid : SATEnqueue.varIndex word < l.vars.toNat) :
    m.getD (l.assign_at + (word >>> (1 : UInt32))).toNat 0 = value l m (SATEnqueue.varIndex word) := by
  rw [addr p.assignments (sh word ▸ valid), sh]; rfl

/-- Both reads of a physical clause slot are present in the arena, including
when the assignment table actually contains the unassigned word zero. -/
theorem slot_present {l : SatLayout} {m : Array UInt32} {node f i : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (r : Represented l m w f) (hi : i < w.width) :
    let word := literal l m w.start i
    m[l.store_at.toNat + w.start.toNat + i.toNat]? = some word ∧
    m[l.assign_at.toNat + SATEnqueue.varIndex word]? = some (value l m (SATEnqueue.varIndex word)) := by
  have store := p.store.1
  have assignments := p.assignments.1
  have clause := r.stored
  have inside := UInt32.lt_iff_toNat_lt.mp hi
  have valid := (r.active i hi).1
  have read (k : Nat) (h : k < m.size) : m[k]? = some (m.getD k 0) := by
    simp [Array.getD_eq_getD_getElem?, h]
  constructor
  · rw [literal, storeAddr p r hi]; exact read _ (by omega)
  · exact read _ (by omega)

/-- Clause membership is precisely membership of a physically present literal
slot. The length and start here are read from the visited clause's own header. -/
theorem mem_clauseAt {l : SatLayout} {m : Array UInt32} {node f : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (lit : RupCheck.Literal) :
    lit ∈ clauseAt l m w.clause ↔ ∃ i : UInt32, i < w.width ∧ SATModel.literal (literal l m w.start i) = lit := by
  have header : clauseAt l m w.clause =
      (SATModel.rawClause m (l.store_at.toNat + w.start.toNat) w.width.toNat).map SATModel.literal := by
    subst w
    simp only [clauseAt, readWatch, addr p.starts (clauseBound p), addr p.lengths (clauseBound p)]
  rw [header]
  simp only [SATModel.rawClause, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨word, ⟨i, hi, rfl⟩, rfl⟩
    have narrow : (UInt32.ofNat i).toNat = i := Nat.mod_eq_of_lt (by have := w.width.toNat_lt; omega)
    have inside : UInt32.ofNat i < w.width := UInt32.lt_iff_toNat_lt.mpr (by rw [narrow]; exact hi)
    exact ⟨_, inside, by simp only [literal, storeAddr p r inside, narrow]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i.toNat, UInt32.lt_iff_toNat_lt.mp hi, by rw [literal, storeAddr p r hi]⟩, rfl⟩

private theorem code_eq (word : UInt32) : 1 + (word &&& 1) = SATEnqueue.assignedValue word := by
  exact Option.some.inj (SATEnqueue.literal_true word 0).1

private theorem assigned_iff {l : SatLayout} {m : Array UInt32} {a : RupCheck.Assignment} {word : UInt32}
    (extends_ : Extends l m a) (valid : SATEnqueue.varIndex word < l.vars.toNat)
    (code : value l m (SATEnqueue.varIndex word) = 1 ∨ value l m (SATEnqueue.varIndex word) = 2) :
    RupCheck.Holds a (SATModel.literal word) ↔ value l m (SATEnqueue.varIndex word) = 1 + (word &&& 1) := by
  have polarity := SATModel.literal_value_sound word (SATEnqueue.assignedValue word) 0 (SATEnqueue.literal_true word 0).2
  have wanted : SATEnqueue.assignedValue word = 1 ∨ SATEnqueue.assignedValue word = 2 := by
    unfold SATEnqueue.assignedValue; split <;> simp
  have index : (word / 2).toNat = SATEnqueue.varIndex word := by rw [UInt32.toNat_div]; rfl
  change a (word / 2).toNat = (word % 2 == 1) ↔ _
  rw [index, ← polarity, code_eq]
  obtain ⟨isFalse, isTrue⟩ := extends_ _ valid
  rcases code with one | two
  · rw [isFalse one, one]
    rcases wanted with h | h <;> simp [h]
  · rw [isTrue two, two]
    rcases wanted with h | h <;> simp [h]

private theorem assigned {v : UInt32} (active : v.toNat ≤ 2) (nonzero : v ≠ 0) : v = 1 ∨ v = 2 := by
  have nz : v.toNat ≠ 0 := fun h => nonzero (UInt32.toNat_inj.mp h)
  exact (show v.toNat = 1 ∨ v.toNat = 2 by omega).imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp

/-- A true cached blocker witnesses the physical clause in every completion.
Only its own opposite slot needs to hold a true literal; the unwatched suffix
can contain unassigned variables or an available replacement. -/
theorem blocker_satisfies {l : SatLayout} {m : Array UInt32} {f node : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (wide : 2 ≤ w.width) (hit : w.value = 1 + (w.other &&& 1))
    {a : RupCheck.Assignment} (ext : Extends l m a) : RupCheck.SatisfiesClause a (clauseAt l m w.clause) := by
  have small : w.slot ≤ 1 := read ▸ UInt32.and_le_right
  have inside : 1 - w.slot < w.width := by
    apply UInt32.lt_iff_toNat_lt.mpr
    rw [UInt32.toNat_sub_of_le _ _ small]
    have := UInt32.le_iff_toNat_le.mp wide
    change 2 ≤ w.width.toNat at this
    change 1 - w.slot.toNat < w.width.toNat
    omega
  have validCode := r.active _ inside
  rw [r.cached] at validCode
  have valid := validCode.1
  have raw : w.value = value l m (SATEnqueue.varIndex w.other) := by
    have physical : w.value = SignedLookup.decode (SignedLookup.read l m w.other) w.other := read ▸ rfl
    rw [physical,r.signed w.other valid]
    exact SignedLookup.decode_encode _ _ (UInt32.le_iff_toNat_le.mpr validCode.2)
  have code := raw.symm.trans hit
  have boolean : value l m (SATEnqueue.varIndex w.other) = 1 ∨ value l m (SATEnqueue.varIndex w.other) = 2 := by
    rw [code, code_eq]; unfold SATEnqueue.assignedValue; split <;> simp
  exact ⟨_, (mem_clauseAt p read r _).mpr ⟨_, inside, congrArg SATModel.literal r.cached⟩,
    (assigned_iff ext valid boolean).mpr code⟩

/-- The assigned word for the literal that triggered this watch disagrees
with its polarity. This is the local premise supplied by a falsified trail literal. -/
def AssignedFalse (l : SatLayout) (m : Array UInt32) (word : UInt32) : Prop :=
  value l m (SATEnqueue.varIndex word) ≠ 0 ∧ value l m (SATEnqueue.varIndex word) ≠ 1 + (word &&& 1)

theorem varIndex_negated (word : UInt32) : SATEnqueue.varIndex (word ^^^ 1) = SATEnqueue.varIndex word := by
  simp only [SATEnqueue.varIndex, UInt32.toNat_xor, UInt32.toNat_one]
  change (word.toNat ^^^ 1) / 2^1 = word.toNat / 2^1
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  simp [Nat.shiftRight_eq_div_pow]

/-- The queue visits the negation of its dequeued literal. Its current
assignment, when it still agrees with the trail, supplies the false trigger. -/
theorem opposite_false {l : SatLayout} {m : Array UInt32} {word : UInt32}
    (onTrail : value l m (SATEnqueue.varIndex word) = SATEnqueue.assignedValue word) :
    AssignedFalse l m (word ^^^ 1) := by
  have parity : ((word.toNat ^^^ 1) % 2 = 1) ↔ ¬ word.toNat % 2 = 1 := by simp
  unfold AssignedFalse
  rw [varIndex_negated, onTrail, code_eq]
  unfold SATEnqueue.assignedValue
  simp only [UInt32.toNat_xor, UInt32.toNat_one]
  by_cases even : word.toNat % 2 = 0
  · have odd : (word.toNat ^^^ 1) % 2 = 1 := parity.mpr (by omega)
    simp [even, show (word.toNat ^^^ 1) % 2 ≠ 0 by omega]
  · have zero : (word.toNat ^^^ 1) % 2 = 0 := by omega
    simp [even, zero]

private theorem nonHolds {l : SatLayout} {m : Array UInt32} {a : RupCheck.Assignment} {word : UInt32}
    (extends_ : Extends l m a) (valid : SATEnqueue.varIndex word < l.vars.toNat)
    (active : (value l m (SATEnqueue.varIndex word)).toNat ≤ 2) (false_ : AssignedFalse l m word) :
    ¬ RupCheck.Holds a (SATModel.literal word) :=
  fun h => false_.2 ((assigned_iff extends_ valid (assigned active false_.1)).mp h)

private theorem watches {l : SatLayout} {m : Array UInt32} {node : UInt32} {circ : Bool} {w : Watch}
    (read : readWatch l m circ node = w) (closed : Exhausted l m w) :
    (w.slot.toNat = 0 ∨ w.slot.toNat = 1) ∧ (1 - w.slot).toNat = 1 - w.slot.toNat ∧
      2 ≤ w.width.toNat := by
  have masked : w.slot = node &&& 1 := read ▸ rfl
  have small : w.slot ≤ 1 := masked ▸ UInt32.and_le_right
  have bound := UInt32.le_iff_toNat_le.mp small
  change w.slot.toNat ≤ 1 at bound
  refine ⟨by omega, ?_, ?_⟩
  · rw [UInt32.toNat_sub_of_le _ _ small]; rfl
  · rcases closed.admitted with h | ⟨lo, hi⟩
    · rw [h]; decide
    · have low : 2 ≤ w.cursor.toNat := UInt32.le_iff_toNat_le.mp lo
      have := UInt32.lt_iff_toNat_lt.mp hi
      omega

/-- Every slot except the cached opposite watch has already been falsified. -/
theorem other_slots_false {l : SatLayout} {m : Array UInt32} {f node i : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (closed : Exhausted l m w) (triggered : AssignedFalse l m f)
    (hi : i < w.width) (other : i ≠ 1 - w.slot) : AssignedFalse l m (literal l m w.start i) := by
  obtain ⟨slot, opposite, width⟩ := watches read closed
  have valid := (r.active i hi).1
  by_cases watched : i = w.slot
  · simpa only [watched, r.trigger] using triggered
  · have suffix : 2 ≤ i := by
      apply UInt32.le_iff_toNat_le.mpr
      have ho : i.toNat ≠ (1 - w.slot).toNat := fun eq => other (UInt32.toNat_inj.mp eq)
      have hw : i.toNat ≠ w.slot.toNat := fun eq => watched (UInt32.toNat_inj.mp eq)
      change 2 ≤ i.toNat
      omega
    have miss := closed.unavailable i suffix hi
    change decide (SignedLookup.read l m (literal l m w.start i) < 2) = false at miss
    rw [r.signed _ valid] at miss
    simpa [AssignedFalse,SignedLookup.open_iff,value] using miss

/-- Once the suffix search is exhausted and the triggered watch is false,
the original physical clause is satisfied precisely when its cached opposite
literal holds. This applies to every completion of the existing live assignments. -/
theorem clause_iff_other {l : SatLayout} {m : Array UInt32} {f node : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (closed : Exhausted l m w) (triggered : AssignedFalse l m f)
    {a : RupCheck.Assignment} (extends_ : Extends l m a) :
    RupCheck.SatisfiesClause a (clauseAt l m w.clause) ↔ RupCheck.Holds a (SATModel.literal w.other) := by
  obtain ⟨slot, opposite, width⟩ := watches read closed
  have inside : 1 - w.slot < w.width := UInt32.lt_iff_toNat_lt.mpr (by omega)
  constructor
  · rintro ⟨lit, member, holds⟩
    obtain ⟨i, hi, rfl⟩ := (mem_clauseAt p read r lit).mp member
    by_cases other : i = 1 - w.slot
    · simpa only [other, r.cached] using holds
    obtain ⟨valid, active⟩ := r.active i hi
    apply False.elim
    apply nonHolds extends_ valid active _ holds
    exact other_slots_false p read r closed triggered hi other
  · intro holds
    exact ⟨_, (mem_clauseAt p read r _).mpr ⟨_, inside, congrArg SATModel.literal r.cached⟩, holds⟩

theorem other_value {l : SatLayout} {m : Array UInt32} {f node : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (closed : Exhausted l m w) :
    w.value = value l m (SATEnqueue.varIndex w.other) ∧ SATEnqueue.varIndex w.other < l.vars.toNat ∧
      (value l m (SATEnqueue.varIndex w.other)).toNat ≤ 2 := by
  obtain ⟨_, opposite, width⟩ := watches read closed
  have inside : 1 - w.slot < w.width := UInt32.lt_iff_toNat_lt.mpr (by omega)
  have ok := r.active _ inside
  rw [r.cached] at ok
  refine ⟨?_, ok⟩
  have physical : w.value = SignedLookup.decode (SignedLookup.read l m w.other) w.other := read ▸ rfl
  rw [physical,r.signed w.other ok.1]
  exact SignedLookup.decode_encode _ _ (UInt32.le_iff_toNat_le.mpr ok.2)

private theorem agrees_enqueued (a : RupCheck.Assignment) (word : UInt32) :
    ((SATEnqueue.assignedValue word = 1 → a (SATEnqueue.varIndex word) = false) ∧
     (SATEnqueue.assignedValue word = 2 → a (SATEnqueue.varIndex word) = true)) ↔
      RupCheck.Holds a (SATModel.literal word) := by
  have polarity := SATModel.literal_value_sound word (SATEnqueue.assignedValue word) 0 (SATEnqueue.literal_true word 0).2
  have index : (word / 2).toNat = SATEnqueue.varIndex word := by rw [UInt32.toNat_div]; rfl
  change _ ↔ a (word / 2).toNat = (word % 2 == 1)
  rw [index, ← polarity]
  unfold SATEnqueue.assignedValue
  split <;> simp

theorem assignment_unchanged {l : SatLayout} {m out : Array UInt32} {word reason : UInt32}
    (ready : SATEnqueue.Ready l m word) (step : SATEnqueue.Enqueued l m out word reason)
    (v : Nat) (valid : v < l.vars.toNat) (other : v ≠ SATEnqueue.varIndex word) :
    value l out v = value l m v := by
  have al := ready.assignBeforeLevel
  have lr := ready.levelBeforeReason
  have rt := ready.reasonBeforeTrail
  have ts := ready.trailBeforeState
  have cache := ready.trailBeforeSigned
  have distinct := step.frame (l.assign_at.toNat + v)
    (by unfold SATEnqueue.assignSlot; omega)
    (by unfold SATEnqueue.levelSlot; omega) (by unfold SATEnqueue.reasonSlot; omega)
    (by unfold SATEnqueue.trailSlot; omega) (by unfold SATEnqueue.countSlot; omega)
    (by unfold SATEnqueue.signedSlot; omega) (by unfold SATEnqueue.signedSlot; omega)
  simp only [value, Array.getD_eq_getD_getElem?, distinct]

/-- Enqueuing into a free slot preserves precisely the old completions in
which the enqueued literal holds. All other variable words retain their values. -/
theorem enqueue_extends {l : SatLayout} {m out : Array UInt32} {word reason : UInt32}
    (free : value l m (SATEnqueue.varIndex word) = 0) (ready : SATEnqueue.Ready l m word)
    (step : SATEnqueue.Enqueued l m out word reason) (a : RupCheck.Assignment) :
    Extends l out a ↔ Extends l m a ∧ RupCheck.Holds a (SATModel.literal word) := by
  have wrote : value l out (SATEnqueue.varIndex word) = SATEnqueue.assignedValue word := step.assignment
  constructor
  · intro after
    refine ⟨?_, (agrees_enqueued a word).mp (wrote ▸ after _ ready.variableValid)⟩
    intro v hv
    by_cases same : v = SATEnqueue.varIndex word
    · simp [same, free]
    · exact assignment_unchanged ready step v hv same ▸ after v hv
  · rintro ⟨before, holds⟩ v hv
    by_cases same : v = SATEnqueue.varIndex word
    · subst v; rw [wrote]; exact (agrees_enqueued a word).mpr holds
    · rw [assignment_unchanged ready step v hv same]; exact before v hv

/-- Every live assignment has a matching literal at a published trail index.
Eliminated and unassigned variables impose no requirement. -/
def TrailCovers (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ v, v < l.vars.toNat → (value l m v = 1 ∨ value l m v = 2) →
    ∃ i, i < (SATEnqueue.trailCount l m).toNat ∧
      let entry := m.getD (SATEnqueue.trailSlot l i) 0
      SATEnqueue.varIndex entry = v ∧ SATEnqueue.assignedValue entry = value l m v

theorem TrailCovers.enqueue {l : SatLayout} {m out : Array UInt32} {word reason : UInt32}
    (covered : TrailCovers l m) (ready : SATEnqueue.Ready l m word)
    (step : SATEnqueue.Enqueued l m out word reason) : TrailCovers l out := by
  intro v valid live
  have count := step.count
  by_cases eq : v = SATEnqueue.varIndex word
  · subst v
    exact ⟨(SATEnqueue.trailCount l m).toNat, by omega, by rw [step.appended]; exact ⟨rfl, step.assignment.symm⟩⟩
  · have same := assignment_unchanged ready step v valid eq
    obtain ⟨i, hi, varEq, code⟩ := covered v valid (same ▸ live)
    exact ⟨i, by omega, by rw [step.priorTrail i hi, same]; exact ⟨varEq, code⟩⟩

private theorem opposite_literal {a b : UInt32} (index : SATEnqueue.varIndex a = SATEnqueue.varIndex b)
    (different : SATEnqueue.assignedValue a ≠ SATEnqueue.assignedValue b) :
    SATModel.literal a = RupCheck.negate (SATModel.literal b) := by
  have code (x : UInt32) := SATModel.literal_value_sound x _ 0 (SATEnqueue.literal_true x 0).2
  unfold SATModel.literal RupCheck.negate
  have ix : (a / 2).toNat = (b / 2).toNat := by
    rw [UInt32.toNat_div, UInt32.toNat_div]
    exact index
  simp only [RupCheck.Literal.mk.injEq, ix, true_and, ← code]
  unfold SATEnqueue.assignedValue at different ⊢
  split <;> split <;> simp_all

/-- The reason recorded for the new trail slot only uses earlier assignments. -/
def ChronologicalReason (l : SatLayout) (m out : Array UInt32) (word reason : UInt32) : Prop :=
  let pos := (SATEnqueue.trailCount l m).toNat
  out.getD (SATEnqueue.trailSlot l pos) 0 = word ∧ out.getD (SATEnqueue.reasonSlot l word) 0 = reason ∧
    ∀ lit ∈ clauseAt l m reason, lit ≠ SATModel.literal word →
      ∃ i, i < pos ∧ SATModel.literal (out.getD (SATEnqueue.trailSlot l i) 0) = RupCheck.negate lit

/-- The reason inspected by the watch loop is chronological. In the arena
after the enqueue, each other reason literal has its negation strictly before
the new literal. This follows from coverage of the input trail. -/
theorem unit_reason_order {l : SatLayout} {m out : Array UInt32} {f node : UInt32} {circ : Bool} {w : Watch}
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (closed : Exhausted l m w) (triggered : AssignedFalse l m f) (covered : TrailCovers l m)
    (step : SATEnqueue.Enqueued l m out w.other w.clause) :
    ChronologicalReason l m out w.other w.clause := by
  refine ⟨step.appended, step.reasonWord, ?_⟩
  intro lit member differs
  obtain ⟨j, hj, rfl⟩ := (mem_clauseAt p read r lit).mp member
  have other : j ≠ 1 - w.slot := fun eq => differs (by rw [eq, r.cached])
  obtain ⟨valid, active⟩ := r.active j hj
  obtain ⟨nonzero, wrong⟩ := other_slots_false p read r closed triggered hj other
  obtain ⟨i, hi, varEq, code⟩ := covered _ valid (assigned active nonzero)
  refine ⟨i, hi, ?_⟩
  rw [step.priorTrail i hi]
  apply opposite_literal varEq
  rw [code, ← code_eq]
  exact wrong

/-- The production watch step enqueues a chronological reason and preserves
assignment coverage for the next watch visit. -/
theorem unit_chronological {l : SatLayout} {m : Array UInt32} {f node : UInt32} {circ : Bool} {w : Watch}
    (visits hits prev : UInt32) (fuel : Nat) (live : node ≠ SAT_NONE)
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (closed : Exhausted l m w) (triggered : AssignedFalse l m f) (covered : TrailCovers l m)
    (enough : w.width.toNat - 2 < fuel) (free : w.value = 0) (ready : SATEnqueue.Ready l m w.other) :
    ∃ out, ChronologicalReason l m out w.other w.clause ∧ TrailCovers l out ∧
      sat_propagate.loop2 l m SAT_NONE visits hits circ f prev node (fuel + 1) =
        sat_propagate.loop2 l out SAT_NONE (visits + 1) hits circ f node w.next fuel := by
  obtain ⟨out, step, run⟩ := unit l m visits hits f prev node circ fuel live w read closed enough free ready
  exact ⟨out, unit_reason_order p read r closed triggered covered step, covered.enqueue ready step, run⟩

/-- The production unit branch enqueues a previously free variable with this
clause as reason. Every Boolean completion satisfying the reason must satisfy
the literal actually enqueued. -/
theorem unit_sound {l : SatLayout} {m : Array UInt32} {f node : UInt32} {circ : Bool} {w : Watch}
    (visits hits prev : UInt32) (fuel : Nat) (live : node ≠ SAT_NONE)
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (closed : Exhausted l m w) (triggered : AssignedFalse l m f)
    (enough : w.width.toNat - 2 < fuel) (free : w.value = 0) (ready : SATEnqueue.Ready l m w.other) :
    value l m (SATEnqueue.varIndex w.other) = 0 ∧
    ∃ out, SATEnqueue.Enqueued l m out w.other w.clause ∧
      (∀ a, Extends l out a ↔ Extends l m a ∧ RupCheck.SatisfiesClause a (clauseAt l m w.clause)) ∧
      sat_propagate.loop2 l m SAT_NONE visits hits circ f prev node (fuel + 1) =
        sat_propagate.loop2 l out SAT_NONE (visits + 1) hits circ f node w.next fuel := by
  have fresh := (other_value p read r closed).1.symm.trans free
  obtain ⟨out, writes, run⟩ := unit l m visits hits f prev node circ fuel live w read closed enough free ready
  refine ⟨fresh, out, writes, ?_, run⟩
  intro a
  rw [enqueue_extends fresh ready writes a]
  exact and_congr_right (fun ext => (clause_iff_other p read r closed triggered ext).symm)

/-- The conflict branch returns the index of a physical clause falsified by
every Boolean completion of the live assignment words. -/
theorem conflict_sound {l : SatLayout} {m : Array UInt32} {f node : UInt32} {circ : Bool} {w : Watch}
    (visits hits prev : UInt32) (fuel : Nat) (live : node ≠ SAT_NONE)
    (p : Physical l m node circ) (read : readWatch l m circ node = w) (r : Represented l m w f)
    (closed : Exhausted l m w) (triggered : AssignedFalse l m f)
    (enough : w.width.toNat - 2 < fuel) (assigned_ : w.value ≠ 0) (miss : w.value ≠ 1 + (w.other &&& 1)) :
    (∀ a, Extends l m a → ¬ RupCheck.SatisfiesClause a (clauseAt l m w.clause)) ∧
    sat_propagate.loop2 l m SAT_NONE visits hits circ f prev node (fuel + 1) =
      some (m, w.clause, visits + 1, hits, node, w.next) := by
  obtain ⟨reads, valid, active⟩ := other_value p read r closed
  rw [reads] at assigned_ miss
  refine ⟨fun _ ext sat => nonHolds ext valid active ⟨assigned_, miss⟩
    ((clause_iff_other p read r closed triggered ext).mp sat), ?_⟩
  rw [← reads] at assigned_ miss
  exact conflict l m visits hits f prev node circ fuel live w read closed enough assigned_ miss

end Semantics
end Oak.SATPropagation.WatchVisit
