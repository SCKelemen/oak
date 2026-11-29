/-!
# Oak.Emulation — conformance of logs and the at-least-once queue

`stdlib/testing/emulation.oak` holds an emulator to the real realization of
a port by comparing the logs of the calls both answered
(`check_conforms`). `conforms` is that relation, trace equality on the
recorded observations: an equivalence (`conforms_refl`, `conforms_symm`,
`conforms_trans`) under which every prefix of the emulator's trace is a
prefix of the reference's (`conforms_prefix`), and `checkConforms`, the
call-by-call comparison of the Oak loop, decides it (`checkConforms_iff`).

`stdlib/testing/emulation_queue.oak` is an emulated message queue with
at-least-once delivery. Its model is a list of `(id, visibleAt)` entries in
arrival order:

* `receive_fifo`: a receive returns the first entry visible at `now`, and
  hides it for the timeout unless the early-redelivery draw fired;
* `receive_sent`: a received id is in the queue: it was sent and not
  acknowledged;
* `only_ack_removes_send`, `only_ack_removes_receive`,
  `only_ack_removes_ack`: no id leaves the queue except by its own
  acknowledgement; `ack_removes`: an acknowledged id is gone;
* `ids_unique`: from the empty queue, under any operations, the ids in the
  queue are pairwise distinct, positive, and at most `lastId`;
* `at_least_once`: a received message that is not acknowledged is visible
  again once the timeout has elapsed, and a receive then returns it when
  it is the first visible; `receive_head`: when every entry is visible a
  receive returns the head.

The model's ids and times are naturals. The Oak code keeps ids in `u32` and
times in `u64`; the laws are about runs in which neither wraps.
-/

namespace Oak.Emulation

/-! ## Conformance -/

/-- One answered call: the operation, two operands, and the result. -/
structure Call where
  op : Nat
  a : Nat
  b : Nat
  result : Nat

/-- Two logs conform when they hold the same calls with the same results,
call for call. -/
def conforms (got want : List Call) : Prop := got = want

theorem conforms_refl (log : List Call) : conforms log log := rfl

theorem conforms_symm (got want : List Call) (h : conforms got want) : conforms want got :=
  Eq.symm h

theorem conforms_trans (a b c : List Call) (hab : conforms a b) (hbc : conforms b c) :
    conforms a c :=
  Eq.trans hab hbc

/-- Trace inclusion: every prefix of one log is the same prefix of the
other. -/
theorem conforms_prefix (got want : List Call) (h : conforms got want) (n : Nat) :
    got.take n = want.take n := by
  unfold conforms at h
  rw [h]

/-- The comparison of `check_conforms`: field by field, call by call, and
the same number of calls. -/
def checkConforms : List Call → List Call → Bool
  | [], [] => true
  | g :: gs, w :: ws =>
    (g.op == w.op && g.a == w.a && g.b == w.b && g.result == w.result) && checkConforms gs ws
  | _, _ => false

/-- The executable comparison decides conformance. -/
theorem checkConforms_iff (got want : List Call) :
    checkConforms got want = true ↔ conforms got want := by
  unfold conforms
  induction got generalizing want with
  | nil => cases want <;> simp [checkConforms]
  | cons g gs ih =>
    cases want with
    | nil => simp [checkConforms]
    | cons w ws =>
      cases g
      cases w
      simp [checkConforms, ih, and_assoc]

/-! ## The at-least-once queue -/

structure Entry where
  id : Nat
  visibleAt : Nat

structure Queue where
  entries : List Entry
  lastId : Nat
  timeout : Nat

def empty (timeout : Nat) : Queue := ⟨[], 0, timeout⟩

/-- The ids in the queue, in arrival order. -/
def ids (q : Queue) : List Nat := q.entries.map (·.id)

/-- A successful `queue_send`: a fresh id, visible at once, at the tail. A
send that fails (a full queue, an injected fault) changes nothing. -/
def send (q : Queue) : Queue :=
  { q with entries := q.entries ++ [⟨q.lastId + 1, 0⟩], lastId := q.lastId + 1 }

/-- What a delivery does to the entry: hide it until the timeout has
elapsed, or leave it visible when the early-redelivery draw fired. -/
def bump (now timeout : Nat) (early : Bool) (e : Entry) : Entry :=
  if early then e else { e with visibleAt := now + timeout + 1 }

theorem bump_id (now timeout : Nat) (early : Bool) (e : Entry) :
    (bump now timeout early e).id = e.id := by
  unfold bump; split <;> rfl

/-- The scan of `queue_receive`: the first entry visible at `now`. -/
def receiveFrom (now timeout : Nat) (early : Bool) : List Entry → Option (Nat × List Entry)
  | [] => none
  | e :: rest =>
    if e.visibleAt ≤ now then some (e.id, bump now timeout early e :: rest)
    else
      match receiveFrom now timeout early rest with
      | none => none
      | some (id, rest') => some (id, e :: rest')

/-- `queue_receive`: the id delivered (`none` when nothing is visible) and
the queue after. -/
def receive (q : Queue) (now : Nat) (early : Bool) : Option Nat × Queue :=
  match receiveFrom now q.timeout early q.entries with
  | none => (none, q)
  | some (id, entries) => (some id, { q with entries := entries })

/-- Remove the first entry with the id. -/
def removeId (id : Nat) : List Entry → List Entry
  | [] => []
  | e :: rest => if e.id = id then rest else e :: removeId id rest

/-- `queue_ack`: id 0 is never a message. -/
def ack (q : Queue) (id : Nat) : Queue :=
  if id = 0 then q else { q with entries := removeId id q.entries }

theorem receiveFrom_spec (now timeout : Nat) (early : Bool) (l : List Entry) (id : Nat)
    (l' : List Entry) (h : receiveFrom now timeout early l = some (id, l')) :
    ∃ pre e post, l = pre ++ e :: post ∧ e.id = id ∧ e.visibleAt ≤ now ∧
      (∀ x ∈ pre, now < x.visibleAt) ∧ l' = pre ++ bump now timeout early e :: post := by
  induction l generalizing l' with
  | nil => simp [receiveFrom] at h
  | cons e rest ih =>
    unfold receiveFrom at h
    split at h
    · rename_i hvis
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], e, rest, rfl, h.1, hvis, fun _ hx => absurd hx List.not_mem_nil, h.2.symm⟩
    · rename_i hvis
      split at h
      · simp at h
      · rename_i id' rest' hrec
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨pre, e', post, hl, hid, hv, hpre, hl'⟩ := ih rest' hrec
        refine ⟨e :: pre, e', post, by rw [hl]; rfl, hid, hv, ?_, by rw [hl']; rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · omega
        · exact hpre x hmem

theorem receiveFrom_first (now timeout : Nat) (early : Bool) (pre : List Entry) (e : Entry)
    (post : List Entry) (hpre : ∀ x ∈ pre, now < x.visibleAt) (hv : e.visibleAt ≤ now) :
    receiveFrom now timeout early (pre ++ e :: post) =
      some (e.id, pre ++ bump now timeout early e :: post) := by
  induction pre with
  | nil => simp [receiveFrom, hv]
  | cons x pre ih =>
    have hx : ¬ x.visibleAt ≤ now := by
      have := hpre x List.mem_cons_self
      omega
    have ih' := ih (fun y hy => hpre y (List.mem_cons_of_mem _ hy))
    simp only [List.cons_append, receiveFrom, hx, ↓reduceIte, ih']

/-- A receive returns the first entry visible at `now`: every earlier entry
is hidden. The queue after differs only in that entry's visibility. -/
theorem receive_fifo (q q' : Queue) (now : Nat) (early : Bool) (id : Nat)
    (h : receive q now early = (some id, q')) :
    ∃ pre e post, q.entries = pre ++ e :: post ∧ e.id = id ∧ e.visibleAt ≤ now ∧
      (∀ x ∈ pre, now < x.visibleAt) ∧
      q'.entries = pre ++ bump now q.timeout early e :: post ∧
      q'.lastId = q.lastId ∧ q'.timeout = q.timeout := by
  unfold receive at h
  split at h
  · simp at h
  · rename_i id' entries hrec
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pre, e, post, hl, hid, hv, hpre, hl'⟩ := receiveFrom_spec _ _ _ _ _ _ hrec
    exact ⟨pre, e, post, hl, hid, hv, hpre, hl', rfl, rfl⟩

/-- The converse: the first visible entry is the one a receive returns. -/
theorem receive_first_visible (q : Queue) (now : Nat) (early : Bool) (pre : List Entry)
    (e : Entry) (post : List Entry) (hq : q.entries = pre ++ e :: post)
    (hpre : ∀ x ∈ pre, now < x.visibleAt) (hv : e.visibleAt ≤ now) :
    (receive q now early).1 = some e.id := by
  unfold receive
  rw [hq, receiveFrom_first now q.timeout early pre e post hpre hv]

/-- A received id is in the queue: it was sent and has not been
acknowledged. -/
theorem receive_sent (q q' : Queue) (now : Nat) (early : Bool) (id : Nat)
    (h : receive q now early = (some id, q')) : id ∈ ids q := by
  obtain ⟨pre, e, post, hl, hid, _⟩ := receive_fifo q q' now early id h
  unfold ids
  rw [hl, ← hid]
  simp

/-- A receive changes no id and no order: only one entry's visibility. -/
theorem receive_ids (q : Queue) (now : Nat) (early : Bool) :
    ids (receive q now early).2 = ids q := by
  cases hr : receive q now early with
  | mk r q' =>
    cases r with
    | none =>
      unfold receive at hr
      split at hr
      · simp only [Prod.mk.injEq] at hr
        rw [← hr.2]
      · simp at hr
    | some id =>
      obtain ⟨pre, e, post, hl, _, _, _, hl', _⟩ := receive_fifo q q' now early id hr
      unfold ids
      rw [hl, hl']
      simp [bump_id]

theorem receive_lastId (q : Queue) (now : Nat) (early : Bool) :
    (receive q now early).2.lastId = q.lastId := by
  unfold receive
  split <;> rfl

theorem ids_send (q : Queue) : ids (send q) = ids q ++ [q.lastId + 1] := by
  simp [ids, send]

/-- A send removes nothing. -/
theorem only_ack_removes_send (q : Queue) (x : Nat) (hx : x ∈ ids q) : x ∈ ids (send q) := by
  rw [ids_send]
  exact List.mem_append_left _ hx

/-- A receive removes nothing. -/
theorem only_ack_removes_receive (q : Queue) (now : Nat) (early : Bool) (x : Nat)
    (hx : x ∈ ids q) : x ∈ ids (receive q now early).2 := by
  rw [receive_ids]
  exact hx

theorem mem_removeId_of_ne (id x : Nat) (l : List Entry) (hne : x ≠ id)
    (hx : x ∈ l.map (·.id)) : x ∈ (removeId id l).map (·.id) := by
  induction l with
  | nil => exact hx
  | cons e rest ih =>
    unfold removeId
    rcases List.mem_cons.mp hx with heq | hmem
    · split
      · rename_i he
        exact absurd (heq.trans he) hne
      · rw [heq]; exact List.mem_cons_self
    · split
      · exact hmem
      · exact List.mem_cons_of_mem _ (ih hmem)

/-- Acknowledging one id removes no other. -/
theorem only_ack_removes_ack (q : Queue) (id x : Nat) (hne : x ≠ id) (hx : x ∈ ids q) :
    x ∈ ids (ack q id) := by
  unfold ack
  split
  · exact hx
  · exact mem_removeId_of_ne id x q.entries hne hx

theorem removeId_sublist (id : Nat) (l : List Entry) : (removeId id l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons e rest ih =>
    unfold removeId
    split
    · exact List.sublist_cons_self e rest
    · exact ih.cons_cons e

theorem ids_ack_sublist (q : Queue) (id : Nat) : (ids (ack q id)).Sublist (ids q) := by
  unfold ack
  split
  · exact List.Sublist.refl _
  · exact (removeId_sublist id q.entries).map _

theorem not_mem_removeId (id : Nat) (l : List Entry) (hnd : (l.map (·.id)).Nodup) :
    id ∉ (removeId id l).map (·.id) := by
  induction l with
  | nil => exact List.not_mem_nil
  | cons e rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold removeId
    split
    · rename_i he
      rw [← he]; exact hnd.1
    · rename_i he
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem
      · exact he heq.symm
      · exact ih hnd.2 hmem

/-- With distinct ids, an acknowledged message is gone for good. -/
theorem ack_removes (q : Queue) (id : Nat) (hid : id ≠ 0) (hnd : (ids q).Nodup) :
    id ∉ ids (ack q id) := by
  unfold ack
  rw [if_neg hid]
  exact not_mem_removeId id q.entries hnd

/-! ## The id invariant -/

inductive Op where
  | send
  | receive (now : Nat) (early : Bool)
  | ack (id : Nat)

def apply (q : Queue) : Op → Queue
  | .send => send q
  | .receive now early => (receive q now early).2
  | .ack id => ack q id

def run (q : Queue) (ops : List Op) : Queue := ops.foldl apply q

/-- The ids in the queue are pairwise distinct, positive, and at most
`lastId`. -/
def Inv (q : Queue) : Prop := (ids q).Nodup ∧ ∀ x ∈ ids q, 0 < x ∧ x ≤ q.lastId

theorem inv_apply (q : Queue) (op : Op) (h : Inv q) : Inv (apply q op) := by
  obtain ⟨hnd, hb⟩ := h
  cases op with
  | send =>
    refine ⟨?_, ?_⟩
    · show (ids (send q)).Nodup
      rw [ids_send]
      refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha b hb' hab
      rw [List.mem_singleton.mp hb'] at hab
      have := (hb a ha).2
      omega
    · intro x hx
      have hx' : x ∈ ids q ++ [q.lastId + 1] := by rw [← ids_send]; exact hx
      show 0 < x ∧ x ≤ q.lastId + 1
      rcases List.mem_append.mp hx' with hold | hnew
      · have := hb x hold
        omega
      · rw [List.mem_singleton.mp hnew]
        omega
  | receive now early =>
    refine ⟨?_, ?_⟩
    · show (ids (receive q now early).2).Nodup
      rw [receive_ids]; exact hnd
    · intro x hx
      have hx' : x ∈ ids q := by rw [← receive_ids q now early]; exact hx
      show 0 < x ∧ x ≤ (receive q now early).2.lastId
      rw [receive_lastId]
      exact hb x hx'
  | ack id =>
    have hsub := ids_ack_sublist q id
    refine ⟨hnd.sublist hsub, ?_⟩
    intro x hx
    have hl : (ack q id).lastId = q.lastId := by
      unfold ack; split <;> rfl
    show 0 < x ∧ x ≤ (ack q id).lastId
    rw [hl]
    exact hb x (hsub.subset hx)

theorem inv_run (q : Queue) (ops : List Op) (h : Inv q) : Inv (run q ops) := by
  induction ops generalizing q with
  | nil => exact h
  | cons op rest ih => exact ih (apply q op) (inv_apply q op h)

/-- From the empty queue, under any sequence of operations, the ids in the
queue are pairwise distinct, positive, and at most `lastId`. -/
theorem ids_unique (timeout : Nat) (ops : List Op) :
    (ids (run (empty timeout) ops)).Nodup ∧
      ∀ x ∈ ids (run (empty timeout) ops), 0 < x ∧ x ≤ (run (empty timeout) ops).lastId :=
  inv_run (empty timeout) ops
    ⟨List.nodup_nil, fun _ hx => absurd hx List.not_mem_nil⟩

/-! ## At least once -/

/-- When every entry is visible, a receive on a non-empty queue returns the
head: the oldest message. -/
theorem receive_head (q : Queue) (now : Nat) (early : Bool) (e : Entry) (rest : List Entry)
    (hq : q.entries = e :: rest) (hv : ∀ x ∈ q.entries, x.visibleAt ≤ now) :
    (receive q now early).1 = some e.id :=
  receive_first_visible q now early [] e rest hq (fun _ hx => absurd hx List.not_mem_nil)
    (hv e (by rw [hq]; exact List.mem_cons_self))

/-- A delivered message that is not acknowledged is delivered again: after a
receive of `id` at `now`, the message is still in the queue and visible at
every time past the timeout, and a receive at such a time returns it
whenever no older message is visible then. -/
theorem at_least_once (q q' : Queue) (now now' : Nat) (early early' : Bool) (id : Nat)
    (h : receive q now early = (some id, q')) (hlater : now + q.timeout + 1 ≤ now') :
    ∃ pre e post, q'.entries = pre ++ e :: post ∧ e.id = id ∧ e.visibleAt ≤ now' ∧
      ((∀ x ∈ pre, now' < x.visibleAt) → (receive q' now' early').1 = some id) := by
  obtain ⟨pre, e, post, _, hid, hv, _, hl', _, _⟩ := receive_fifo q q' now early id h
  have hvis : (bump now q.timeout early e).visibleAt ≤ now' := by
    unfold bump
    split
    · omega
    · exact hlater
  refine ⟨pre, bump now q.timeout early e, post, hl', ?_, hvis, ?_⟩
  · rw [bump_id]; exact hid
  · intro hpre
    rw [receive_first_visible q' now' early' pre _ post hl' hpre hvis, bump_id, hid]

end Oak.Emulation
