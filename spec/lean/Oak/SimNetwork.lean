/-!
# Oak.SimNetwork — the simulated network and the event queue

`stdlib/testing/simulation.oak` simulates a network whose every fault is a
draw from the choice tape. This module is its model as a step function over
lists: `flight` is the multiset of message ids in flight, `sent` the ids
sent, `delivered` the ids delivered. The fault draws are the parameters of
the actions, as they are the tape's in the Oak code:

* `send id lose dup`: the message is recorded as sent; it enters flight
  once, twice when the duplicate draw fires, or not at all when it is lost
  (the loss draw, a cut link, a sender that is down);
* `deliver k drop`: the `k`-th message in flight leaves it; it is delivered
  unless `drop` (the receiver is down or the link is cut).

For every action list from the empty state: nothing is delivered or in
flight that was not sent (`no_forgery`); a message is delivered at most
twice per send (`duplication_bound`) and at most once without a duplicate
draw (`no_dup_at_most_once`); and with no fault draw at all every sent
message is in flight or delivered exactly once (`no_loss_without_fault`).
`run_append`: a run is determined prefix by prefix.

`Oak.SimNetwork.Queue` models the event queue of `stdlib/testing.oak`
(`sim_next`): `next` removes one event of earliest time, the choice `k`
picking among ties. Nothing is lost or duplicated (`next_perm`), the event
returned is earliest (`next_min`), and draining a queue yields
nondecreasing times (`drain_sorted`) and every event once (`drain_perm`).
The model removes the chosen event by index; the Oak code moves the last
event into its place, which is the same multiset.
-/

namespace Oak.SimNetwork

structure State where
  flight : List Nat
  sent : List Nat
  delivered : List Nat

inductive Action where
  | send (id : Nat) (lose dup : Bool)
  | deliver (k : Nat) (drop : Bool)

/-- The action draws a duplicate. -/
def Action.dups : Action → Bool
  | .send _ lose dup => !lose && dup
  | .deliver _ _ => false

/-- The action draws a fault of any kind: loss, duplication, or a drop at
delivery. -/
def Action.faulty : Action → Bool
  | .send _ lose dup => lose || dup
  | .deliver _ drop => drop

def step (s : State) : Action → State
  | .send id lose dup =>
    { s with
      sent := id :: s.sent
      flight := if lose then s.flight else if dup then id :: id :: s.flight else id :: s.flight }
  | .deliver k drop =>
    match s.flight[k]? with
    | none => s
    | some id =>
      { s with
        flight := s.flight.eraseIdx k
        delivered := if drop then s.delivered else id :: s.delivered }

def run (s : State) (actions : List Action) : State := actions.foldl step s

def empty : State := ⟨[], [], []⟩

/-- A run is determined prefix by prefix. -/
theorem run_append (s : State) (a b : List Action) : run s (a ++ b) = run (run s a) b :=
  List.foldl_append

theorem run_cons (s : State) (a : Action) (rest : List Action) :
    run s (a :: rest) = run (step s a) rest := rfl

/-- Removing the element at an index removes one occurrence of it. -/
theorem count_eraseIdx (l : List Nat) (k id x : Nat) (h : l[k]? = some id) :
    (l.eraseIdx k).count x + (if id = x then 1 else 0) = l.count x := by
  induction l generalizing k with
  | nil => simp at h
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.eraseIdx_zero, List.tail_cons, List.count_cons, beq_iff_eq]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have := ih k h
      simp only [List.eraseIdx_cons_succ, List.count_cons]
      omega

/-- Copies of `x` delivered or in flight. -/
def live (s : State) (x : Nat) : Nat := s.delivered.count x + s.flight.count x

theorem live_step_le (s : State) (a : Action) (x : Nat) :
    live (step s a) x + 2 * s.sent.count x ≤ live s x + 2 * (step s a).sent.count x := by
  cases a with
  | send id lose dup =>
    by_cases hx : id = x <;> cases lose <;> cases dup <;>
      simp [step, live, hx] <;> omega
  | deliver k drop =>
    cases hk : s.flight[k]? with
    | none => simp [step, hk]
    | some id =>
      have := count_eraseIdx s.flight k id x hk
      by_cases hx : id = x <;> cases drop <;>
        simp [step, live, hk, hx] at this ⊢ <;> omega

theorem live_step_nodup (s : State) (a : Action) (x : Nat) (hd : a.dups = false) :
    live (step s a) x + s.sent.count x ≤ live s x + (step s a).sent.count x := by
  cases a with
  | send id lose dup =>
    by_cases hx : id = x <;> cases lose <;> cases dup <;>
      simp [step, live, hx, Action.dups] at hd ⊢ <;> omega
  | deliver k drop =>
    cases hk : s.flight[k]? with
    | none => simp [step, hk]
    | some id =>
      have := count_eraseIdx s.flight k id x hk
      by_cases hx : id = x <;> cases drop <;>
        simp [step, live, hk, hx] at this ⊢ <;> omega

theorem live_step_nofault (s : State) (a : Action) (x : Nat) (hf : a.faulty = false) :
    live (step s a) x + s.sent.count x = live s x + (step s a).sent.count x := by
  cases a with
  | send id lose dup =>
    simp only [Action.faulty, Bool.or_eq_false_iff] at hf
    by_cases hx : id = x <;> simp [step, live, hx, hf.1, hf.2] <;> omega
  | deliver k drop =>
    simp only [Action.faulty] at hf
    cases hk : s.flight[k]? with
    | none => simp [step, hk]
    | some id =>
      have := count_eraseIdx s.flight k id x hk
      by_cases hx : id = x <;>
        simp [step, live, hk, hx, hf] at this ⊢ <;> omega

theorem duplication_bound_from (s : State) (actions : List Action) (x d : Nat)
    (h : live s x + d ≤ 2 * s.sent.count x) :
    live (run s actions) x + d ≤ 2 * (run s actions).sent.count x := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih =>
    rw [run_cons]
    apply ih
    have := live_step_le s a x
    omega

/-- A message is delivered or in flight at most twice per send. -/
theorem duplication_bound (actions : List Action) (x : Nat) :
    (run empty actions).delivered.count x + (run empty actions).flight.count x ≤
      2 * (run empty actions).sent.count x :=
  duplication_bound_from empty actions x 0 (by simp [live, empty])

theorem no_dup_from (s : State) (actions : List Action) (x : Nat)
    (hd : ∀ a ∈ actions, a.dups = false) (h : live s x ≤ s.sent.count x) :
    live (run s actions) x ≤ (run s actions).sent.count x := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih =>
    rw [run_cons]
    apply ih _ (fun b hb => hd b (List.mem_cons_of_mem _ hb))
    have := live_step_nodup s a x (hd a List.mem_cons_self)
    omega

/-- Without a duplicate draw a message is delivered or in flight at most
once per send. -/
theorem no_dup_at_most_once (actions : List Action) (x : Nat)
    (hd : ∀ a ∈ actions, a.dups = false) :
    (run empty actions).delivered.count x + (run empty actions).flight.count x ≤
      (run empty actions).sent.count x :=
  no_dup_from empty actions x hd (by simp [live, empty])

theorem no_fault_from (s : State) (actions : List Action) (x : Nat)
    (hf : ∀ a ∈ actions, a.faulty = false) (h : live s x = s.sent.count x) :
    live (run s actions) x = (run s actions).sent.count x := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih =>
    rw [run_cons]
    apply ih _ (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    have := live_step_nofault s a x (hf a List.mem_cons_self)
    omega

/-- Nothing is lost or duplicated except by an explicit fault draw: with no
loss, duplicate or drop, every send is in flight or delivered exactly once. -/
theorem no_loss_without_fault (actions : List Action) (x : Nat)
    (hf : ∀ a ∈ actions, a.faulty = false) :
    (run empty actions).delivered.count x + (run empty actions).flight.count x =
      (run empty actions).sent.count x :=
  no_fault_from empty actions x hf (by simp [live, empty])

/-- Nothing is delivered, and nothing is in flight, that was not sent. -/
theorem no_forgery (actions : List Action) (x : Nat) :
    (x ∈ (run empty actions).delivered → x ∈ (run empty actions).sent) ∧
      (x ∈ (run empty actions).flight → x ∈ (run empty actions).sent) := by
  have hb := duplication_bound actions x
  constructor
  · intro hm
    have := List.count_pos_iff.mpr hm
    exact List.count_pos_iff.mp (by omega)
  · intro hm
    have := List.count_pos_iff.mpr hm
    exact List.count_pos_iff.mp (by omega)

namespace Queue

/-- The earliest time among `t` and the list: the scan of `sim_next`. -/
def earliest (t : Nat) : List Nat → Nat
  | [] => t
  | u :: rest => earliest (min t u) rest

theorem earliest_le (t : Nat) (l : List Nat) : earliest t l ≤ t := by
  induction l generalizing t with
  | nil => exact Nat.le_refl t
  | cons u rest ih => exact Nat.le_trans (ih (min t u)) (Nat.min_le_left t u)

theorem earliest_le_mem (t : Nat) (l : List Nat) (u : Nat) (hu : u ∈ l) : earliest t l ≤ u := by
  induction l generalizing t with
  | nil => exact absurd hu List.not_mem_nil
  | cons v rest ih =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact Nat.le_trans (earliest_le (min t u) rest) (Nat.min_le_right t u)
    · exact ih (min t v) hmem

theorem earliest_mem (t : Nat) (l : List Nat) : earliest t l ∈ t :: l := by
  induction l generalizing t with
  | nil => exact List.mem_cons_self
  | cons u rest ih =>
    rcases List.mem_cons.mp (ih (min t u)) with h | h
    · rw [earliest, h]
      rcases Nat.le_total t u with hle | hle
      · rw [Nat.min_eq_left hle]; exact List.mem_cons_self
      · rw [Nat.min_eq_right hle]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The index of the event of time `e` selected by the choice `k`: the
`k`-th such event, or the last one found when there are fewer. -/
def tieIndex (e : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | t :: rest, k =>
    if t = e then
      match k with
      | 0 => some 0
      | k + 1 =>
        match tieIndex e rest k with
        | some i => some (i + 1)
        | none => some 0
    else (tieIndex e rest k).map (· + 1)

theorem tieIndex_get (e : Nat) (l : List Nat) (k i : Nat) (h : tieIndex e l k = some i) :
    l[i]? = some e := by
  induction l generalizing k i with
  | nil => simp [tieIndex] at h
  | cons t rest ih =>
    unfold tieIndex at h
    split at h
    · rename_i hte
      split at h
      · cases h; simp [hte]
      · rename_i k'
        split at h
        · rename_i j hj
          cases h
          simpa using ih k' j hj
        · cases h; simp [hte]
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using ih k j hj

theorem tieIndex_some (e : Nat) (l : List Nat) (k : Nat) (h : e ∈ l) :
    ∃ i, tieIndex e l k = some i := by
  induction l generalizing k with
  | nil => exact absurd h List.not_mem_nil
  | cons t rest ih =>
    unfold tieIndex
    split
    · split
      · exact ⟨0, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨0, rfl⟩
    · rename_i hte
      rcases List.mem_cons.mp h with heq | hmem
      · exact absurd heq.symm hte
      · obtain ⟨i, hi⟩ := ih k hmem
        exact ⟨i + 1, by rw [hi]; rfl⟩

/-- `sim_next`: remove one event of earliest time, `k` choosing among ties.
`none` on an empty queue (the Oak code asserts the queue is not empty). -/
def next (q : List Nat) (k : Nat) : Option (Nat × List Nat) :=
  match q with
  | [] => none
  | t :: rest =>
    match tieIndex (earliest t rest) (t :: rest) k with
    | none => none
    | some i => some (earliest t rest, (t :: rest).eraseIdx i)

theorem perm_cons_eraseIdx (l : List Nat) (i e : Nat) (h : l[i]? = some e) :
    l.Perm (e :: l.eraseIdx i) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact List.Perm.refl _
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.eraseIdx_cons_succ]
      exact ((ih i h).cons a).trans (List.Perm.swap e a _)

theorem next_spec (q : List Nat) (k t : Nat) (q' : List Nat) (h : next q k = some (t, q')) :
    q.Perm (t :: q') ∧ ∀ u ∈ q, t ≤ u := by
  unfold next at h
  split at h
  · simp at h
  · rename_i a rest
    split at h
    · simp at h
    · rename_i i hi
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨perm_cons_eraseIdx _ i _ (tieIndex_get _ _ k i hi), ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact earliest_le u rest
      · exact earliest_le_mem a rest u hmem

/-- `next` loses and duplicates nothing: the event returned together with
the remaining queue is a permutation of the queue. -/
theorem next_perm (q : List Nat) (k t : Nat) (q' : List Nat) (h : next q k = some (t, q')) :
    q.Perm (t :: q') :=
  (next_spec q k t q' h).1

/-- The event returned is no later than any event in the queue. -/
theorem next_min (q : List Nat) (k t : Nat) (q' : List Nat) (h : next q k = some (t, q'))
    (u : Nat) (hu : u ∈ q) : t ≤ u :=
  (next_spec q k t q' h).2 u hu

/-- `next` succeeds on every non-empty queue, whatever the choice. -/
theorem next_total (q : List Nat) (k : Nat) (hq : q ≠ []) : ∃ t q', next q k = some (t, q') := by
  cases q with
  | nil => exact absurd rfl hq
  | cons a rest =>
    obtain ⟨i, hi⟩ := tieIndex_some (earliest a rest) (a :: rest) k (earliest_mem a rest)
    exact ⟨earliest a rest, (a :: rest).eraseIdx i, by simp only [next, hi]⟩

/-- Call `next` once per choice, with no event scheduled in between; the
times returned, in order. -/
def drain (q : List Nat) : List Nat → List Nat
  | [] => []
  | k :: ks =>
    match next q k with
    | none => []
    | some (t, q') => t :: drain q' ks

theorem drain_subset (q : List Nat) (ks : List Nat) (u : Nat) (hu : u ∈ drain q ks) : u ∈ q := by
  induction ks generalizing q with
  | nil => simp [drain] at hu
  | cons k ks ih =>
    unfold drain at hu
    split at hu
    · simp at hu
    · rename_i t q' hn
      have hperm := next_perm q k t q' hn
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hperm.mem_iff.mpr List.mem_cons_self
      · exact hperm.mem_iff.mpr (List.mem_cons_of_mem _ (ih q' hmem))

/-- Events come out in nondecreasing time order. -/
theorem drain_sorted (q : List Nat) (ks : List Nat) : (drain q ks).Pairwise (· ≤ ·) := by
  induction ks generalizing q with
  | nil => exact List.Pairwise.nil
  | cons k ks ih =>
    unfold drain
    split
    · exact List.Pairwise.nil
    · rename_i t q' hn
      refine List.Pairwise.cons ?_ (ih q')
      intro u hu
      exact next_min q k t q' hn u
        ((next_perm q k t q' hn).mem_iff.mpr (List.mem_cons_of_mem _ (drain_subset q' ks u hu)))

/-- Draining with one choice per event returns every event exactly once. -/
theorem drain_perm (q : List Nat) (ks : List Nat) (hlen : ks.length = q.length) :
    (drain q ks).Perm q := by
  induction ks generalizing q with
  | nil =>
    have : q = [] := List.length_eq_zero_iff.mp hlen.symm
    subst this
    exact List.Perm.refl _
  | cons k ks ih =>
    have hq : q ≠ [] := by
      intro hq; subst hq; simp at hlen
    obtain ⟨t, q', hn⟩ := next_total q k hq
    have hperm := next_perm q k t q' hn
    have hlen' : ks.length = q'.length := by
      have := hperm.length_eq
      simp only [List.length_cons] at this hlen
      omega
    simp only [drain, hn]
    exact ((ih q' hlen').cons t).trans hperm.symm

end Queue

end Oak.SimNetwork
