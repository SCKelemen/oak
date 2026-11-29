/-!
# Oak.Linearizability — histories, witnesses and the search

`stdlib/testing/simulation_history.oak` records a concurrent history and
decides whether it is linearizable (Herlihy and Wing, "Linearizability: A
Correctness Condition for Concurrent Objects", TOPLAS 12(3), 1990) with
respect to a sequential model. This module is the model of that file:

* `IsLinearization` is the definition: an order of operation indices that
  is duplicate-free, in range, contains every completed operation and no
  failed one, never places an operation before one that responded before it
  was invoked, and is a run of the sequential model.
* `witnessValid` is the executable check, the loop of the Oak
  `witness_valid`; `witnessValid_iff` says it decides the definition
  exactly (`witnessValid_sound`, `witnessValid_complete`).
* `linearization_respects_order`: in a linearization, an operation that
  responded before another was invoked appears before it.
* `search` is the Wing and Gong search without the memoization: at each
  step it may place any operation not yet placed, not failed, that no
  unplaced operation precedes and that the model accepts. `search_sound`:
  every order it returns is a linearization. Completeness of the search and
  the correctness of Lowe's memoization are not proved here.
* `failed_irrelevant`: what a failed operation recorded (times, payload)
  does not change which orders are linearizations.

Outcomes. An Oak operation ends `OK`, `FAILED` or `INDETERMINATE`. The model
has two of the three:

* A failed operation (`failed = true`) is known not to have taken effect.
  No linearization contains it (`linearization_no_failed`), it is not
  `Complete`, and it precedes nothing: `settled` is `none` for it, as the
  Oak `settled` is `PENDING` for every outcome other than `OK`. The Oak code
  gets the rest by putting `failed_set` in the placed mask before the search
  and before `witness_valid`; here the failed operations are instead refused
  at the point where they would be placed (`checkFrom`, `search`), so that
  an order never has to mention them.
* An indeterminate operation, and one that never responded, is modeled as
  `done = none` with `failed = false`: the Oak `settled` and `as_seen` map
  an indeterminate operation to a pending one before any comparison and
  before any model call, so the model has no third outcome. Such an
  operation precedes nothing and may be linearized or left out
  (`example_pending_placed`, `example_pending_omitted`).

Per-key checking (`linearizable_per_key`) is not modeled.
-/

namespace Oak.Linearizability

/-- One recorded operation: invocation time, response time (`none` while
pending or when the outcome is indeterminate), whether it is known not to
have taken effect (the Oak outcome `FAILED`), and whatever the model reads
(thread, kind, argument, result). -/
structure Op (α : Type) where
  call : Nat
  done : Option Nat
  failed : Bool
  payload : α

variable {α σ : Type}

/-- The time by which the operation is known to have taken effect (the Oak
`settled`): its response time, and `none` when it is pending or failed. -/
def settled (a : Op α) : Option Nat :=
  if a.failed then none else a.done

/-- `a` took effect and responded strictly before `b` was invoked. A failed
or pending `a` precedes nothing. -/
def precedes (a b : Op α) : Prop :=
  match settled a with
  | some d => d < b.call
  | none => False

instance (a b : Op α) : Decidable (precedes a b) := by
  unfold precedes; split <;> infer_instance

theorem settled_eq_some_iff (a : Op α) (d : Nat) :
    settled a = some d ↔ a.failed = false ∧ a.done = some d := by
  unfold settled
  cases a.failed <;> simp

theorem precedes_iff (a b : Op α) :
    precedes a b ↔ a.failed = false ∧ ∃ d, a.done = some d ∧ d < b.call := by
  unfold precedes
  split
  · rename_i d hd
    have hs := (settled_eq_some_iff a d).mp hd
    constructor
    · intro hlt; exact ⟨hs.1, d, hs.2, hlt⟩
    · intro ⟨_, d', hd', hlt⟩
      rw [hs.2] at hd'; cases hd'; exact hlt
  · rename_i hd
    constructor
    · intro hf; exact absurd hf id
    · intro ⟨hf, d', hd', _⟩
      rw [(settled_eq_some_iff a d').mpr ⟨hf, hd'⟩] at hd; cases hd

/-- A failed operation precedes nothing. -/
theorem not_precedes_of_failed {a : Op α} (b : Op α) (hf : a.failed = true) : ¬ precedes a b := by
  intro hp
  have := ((precedes_iff a b).mp hp).1
  rw [hf] at this; cases this

/-- Operation `i` of the history responded before operation `j` was invoked. -/
def Precedes (h : List (Op α)) (i j : Nat) : Prop :=
  match h[i]?, h[j]? with
  | some a, some b => precedes a b
  | _, _ => False

instance (h : List (Op α)) (i j : Nat) : Decidable (Precedes h i j) := by
  unfold Precedes; split <;> infer_instance

/-- Operation `i` exists, has responded, and did not fail (the Oak
`completed`). -/
def Complete (h : List (Op α)) (i : Nat) : Prop :=
  match h[i]? with
  | some a => a.done.isSome = true ∧ a.failed = false
  | none => False

instance (h : List (Op α)) (i : Nat) : Decidable (Complete h i) := by
  unfold Complete; split <;> infer_instance

theorem Complete.lt {h : List (Op α)} {i : Nat} (hc : Complete h i) : i < h.length := by
  unfold Complete at hc
  split at hc
  · rename_i a ha
    exact (List.getElem?_eq_some_iff.mp ha).1
  · exact absurd hc id

theorem complete_iff (h : List (Op α)) (i : Nat) :
    Complete h i ↔ ∃ op, h[i]? = some op ∧ op.done.isSome = true ∧ op.failed = false := by
  unfold Complete
  cases h[i]? with
  | none => simp
  | some a => simp

/-- Run the sequential model over the operations named by `order`. -/
def runModel (step : σ → Op α → Option σ) (h : List (Op α)) : σ → List Nat → Option σ
  | s, [] => some s
  | s, i :: rest =>
    match h[i]? with
    | none => none
    | some op =>
      match step s op with
      | none => none
      | some s' => runModel step h s' rest

/-- `order` is a linearization of the history `h` for the model `step`
started in `init`. -/
structure IsLinearization (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) : Prop where
  /-- No operation is placed twice. -/
  nodup : order.Nodup
  /-- Every index names an operation. -/
  inRange : ∀ i ∈ order, i < h.length
  /-- Every completed operation is placed. -/
  complete : ∀ i, Complete h i → i ∈ order
  /-- No failed operation is placed. -/
  noFailed : ∀ i ∈ order, ∀ op, h[i]? = some op → op.failed = false
  /-- For positions `p < q`, the operation at `q` did not respond before the
  operation at `p` was invoked. -/
  respects : order.Pairwise (fun a b => ¬ Precedes h b a)
  /-- The model accepts the sequence. -/
  runs : (runModel step h init order).isSome = true

/-- The real-time condition by position. -/
theorem IsLinearization.respects_index {h : List (Op α)} {step : σ → Op α → Option σ}
    {init : σ} {order : List Nat} (lin : IsLinearization h step init order)
    (p q : Nat) (hpq : p < q) (hq : q < order.length) :
    ¬ Precedes h order[q] (order[p]'(Nat.lt_trans hpq hq)) :=
  List.pairwise_iff_getElem.mp lin.respects p q (Nat.lt_trans hpq hq) hq hpq

/-- In a linearization, if operation `i` responded before a different
operation `j` was invoked and both are placed, `i` is placed first. -/
theorem linearization_respects_order {h : List (Op α)} {step : σ → Op α → Option σ}
    {init : σ} {order : List Nat} (lin : IsLinearization h step init order)
    {i j : Nat} (hne : i ≠ j) (hprec : Precedes h i j) (hi : i ∈ order) (hj : j ∈ order) :
    ∃ p q : Nat, p < q ∧ order[p]? = some i ∧ order[q]? = some j := by
  obtain ⟨p, hp, hpi⟩ := List.getElem_of_mem hi
  obtain ⟨q, hq, hqj⟩ := List.getElem_of_mem hj
  refine ⟨p, q, ?_, ?_, ?_⟩
  · rcases Nat.lt_trichotomy p q with hlt | heq | hgt
    · exact hlt
    · subst heq
      rw [hpi] at hqj
      exact absurd hqj hne
    · have := lin.respects_index q p hgt hp
      rw [hpi, hqj] at this
      exact absurd hprec this
  · rw [List.getElem?_eq_getElem hp, hpi]
  · rw [List.getElem?_eq_getElem hq, hqj]

/-- No index of a linearization names a failed operation. -/
theorem linearization_no_failed {h : List (Op α)} {step : σ → Op α → Option σ}
    {init : σ} {order : List Nat} (lin : IsLinearization h step init order)
    {i : Nat} (hi : i ∈ order) {op : Op α} (hop : h[i]? = some op) : op.failed = false :=
  lin.noFailed i hi op hop

/-! ## Prefixes of a linearization -/

/-- `order` is a linearization so far: everything but the requirement that
every completed operation is placed, with the model state it reaches. -/
structure PartialLin (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) (s : σ) : Prop where
  nodup : order.Nodup
  inRange : ∀ i ∈ order, i < h.length
  noFailed : ∀ i ∈ order, ∀ op, h[i]? = some op → op.failed = false
  respects : order.Pairwise (fun a b => ¬ Precedes h b a)
  runs : runModel step h init order = some s

theorem runModel_append (step : σ → Op α → Option σ) (h : List (Op α)) (s : σ)
    (xs ys : List Nat) :
    runModel step h s (xs ++ ys) = (runModel step h s xs).bind (fun s' => runModel step h s' ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    cases hop : h[i]? with
    | none => simp [runModel, hop]
    | some op =>
      cases hst : step s op with
      | none => simp [runModel, hop, hst]
      | some s' => simp [runModel, hop, hst, ih]

theorem PartialLin.nil (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ) :
    PartialLin h step init [] init :=
  ⟨List.nodup_nil, fun _ hi => absurd hi List.not_mem_nil,
    fun _ hi => absurd hi List.not_mem_nil, List.Pairwise.nil, rfl⟩

/-- Extending a partial linearization by one operation is exactly: the
operation is new, it did not respond before any placed operation was
invoked, it did not fail, and the model accepts it. -/
theorem PartialLin.snoc_iff {h : List (Op α)} {step : σ → Op α → Option σ} {init : σ}
    {used : List Nat} {s : σ} (hp : PartialLin h step init used s) (i : Nat) (s' : σ) :
    PartialLin h step init (used ++ [i]) s' ↔
      i ∉ used ∧ (∀ j ∈ used, ¬ Precedes h i j) ∧
        ∃ op, h[i]? = some op ∧ op.failed = false ∧ step s op = some s' := by
  have hrun : runModel step h init (used ++ [i]) = runModel step h s [i] := by
    rw [runModel_append, hp.runs]; rfl
  have hone : runModel step h s [i] = some s' ↔ ∃ op, h[i]? = some op ∧ step s op = some s' := by
    cases hop : h[i]? with
    | none => simp [runModel, hop]
    | some op =>
      cases hst : step s op with
      | none => simp [runModel, hop, hst]
      | some s'' => simp [runModel, hop, hst]
  constructor
  · intro hq
    have hnd := List.nodup_append.mp hq.nodup
    have hpw := List.pairwise_append.mp hq.respects
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      exact hnd.2.2 i hmem i (List.mem_singleton.mpr rfl) rfl
    · intro j hj
      exact hpw.2.2 j hj i (List.mem_singleton.mpr rfl)
    · have hr : runModel step h s [i] = some s' := by rw [← hrun]; exact hq.runs
      obtain ⟨op, hop, hst⟩ := hone.mp hr
      exact ⟨op, hop,
        hq.noFailed i (List.mem_append_right _ (List.mem_singleton.mpr rfl)) op hop, hst⟩
  · intro ⟨hnew, hprec, op, hop, hnf, hst⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hp.nodup, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      exact hnew (hab ▸ ha)
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hp.inRange k hk
      · rw [List.mem_singleton.mp hk]
        exact (List.getElem?_eq_some_iff.mp hop).1
    · intro k hk op' hop'
      rcases List.mem_append.mp hk with hk | hk
      · exact hp.noFailed k hk op' hop'
      · rw [List.mem_singleton.mp hk, hop] at hop'
        cases hop'; exact hnf
    · refine List.pairwise_append.mpr ⟨hp.respects, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.mp hb]
      exact hprec a ha
    · rw [hrun, hone]; exact ⟨op, hop, hst⟩

/-- A prefix of a partial linearization is one. -/
theorem PartialLin.prefix {h : List (Op α)} {step : σ → Op α → Option σ} {init : σ}
    {used rest : List Nat} {s' : σ} (hp : PartialLin h step init (used ++ rest) s') :
    ∃ s, PartialLin h step init used s := by
  have hrun := hp.runs
  rw [runModel_append] at hrun
  obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp hrun
  exact ⟨s, (List.nodup_append.mp hp.nodup).1,
    fun i hi => hp.inRange i (List.mem_append_left _ hi),
    fun i hi => hp.noFailed i (List.mem_append_left _ hi),
    (List.pairwise_append.mp hp.respects).1, hs⟩

/-! ## The witness check -/

/-- The loop of `witness_valid`: `used` is the positions already checked and
`s` the model state after them. Each next index must name an operation that
did not fail, be unused, not have responded before an earlier one was
invoked, and be accepted by the model. The Oak loop starts its mask at
`failed_set`, so that a failed index reads as already used; here that is the
`op.failed` test. -/
def checkFrom (h : List (Op α)) (step : σ → Op α → Option σ) :
    List Nat → σ → List Nat → Option σ
  | _, s, [] => some s
  | used, s, i :: rest =>
    match h[i]? with
    | none => none
    | some op =>
      if op.failed || used.contains i || used.any (fun j => decide (Precedes h i j)) then none
      else
        match step s op with
        | none => none
        | some s' => checkFrom h step (used ++ [i]) s' rest

/-- Every completed operation of the history is in `order`. -/
def allComplete (h : List (Op α)) (order : List Nat) : Bool :=
  (List.range h.length).all (fun i => !decide (Complete h i) || order.contains i)

/-- The executable witness check of `witness_valid`. -/
def witnessValid (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) : Bool :=
  (checkFrom h step [] init order).isSome && allComplete h order

theorem allComplete_iff (h : List (Op α)) (order : List Nat) :
    allComplete h order = true ↔ ∀ i, Complete h i → i ∈ order := by
  unfold allComplete
  rw [List.all_eq_true]
  constructor
  · intro hall i hc
    have := hall i (List.mem_range.mpr hc.lt)
    simpa [hc] using this
  · intro hall i _
    by_cases hc : Complete h i
    · simp [hall i hc]
    · simp [hc]

theorem checkFrom_iff {h : List (Op α)} {step : σ → Op α → Option σ} {init : σ}
    (rest : List Nat) {used : List Nat} {s : σ} (hp : PartialLin h step init used s) :
    (checkFrom h step used s rest).isSome = true ↔
      ∃ s', PartialLin h step init (used ++ rest) s' := by
  induction rest generalizing used s with
  | nil =>
    simp only [checkFrom, Option.isSome_some, List.append_nil, true_iff]
    exact ⟨s, hp⟩
  | cons i rest ih =>
    have happ : used ++ i :: rest = (used ++ [i]) ++ rest := by simp
    rw [happ]
    constructor
    · intro hc
      unfold checkFrom at hc
      split at hc
      · simp at hc
      · rename_i op hop
        split at hc
        · simp at hc
        · rename_i hcond
          split at hc
          · simp at hc
          · rename_i s' hs'
            have hcond' : ¬ ((op.failed = true ∨ i ∈ used) ∨ ∃ j ∈ used, Precedes h i j) := by
              simpa using hcond
            have hnf : op.failed = false := by
              cases hf : op.failed
              · rfl
              · exact absurd (Or.inl (Or.inl hf)) hcond'
            have hp' : PartialLin h step init (used ++ [i]) s' :=
              (hp.snoc_iff i s').mpr
                ⟨fun hm => hcond' (Or.inl (Or.inr hm)),
                  fun j hj hpr => hcond' (Or.inr ⟨j, hj, hpr⟩), op, hop, hnf, hs'⟩
            exact (ih hp').mp hc
    · intro ⟨s'', hq⟩
      obtain ⟨s', hp'⟩ := hq.prefix
      obtain ⟨hnew, hprec, op, hop, hnf, hs'⟩ := (hp.snoc_iff i s').mp hp'
      have hcond : (op.failed || used.contains i ||
          used.any (fun j => decide (Precedes h i j))) = false := by
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff]
        refine ⟨⟨hnf, ?_⟩, ?_⟩
        · simpa using hnew
        · rw [List.any_eq_false]
          intro j hj
          simpa using hprec j hj
      unfold checkFrom
      simp only [hop, hcond, Bool.false_eq_true, ↓reduceIte, hs']
      exact (ih hp').mpr ⟨s'', hq⟩

theorem isLinearization_iff (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) :
    IsLinearization h step init order ↔
      (∃ s, PartialLin h step init order s) ∧ ∀ i, Complete h i → i ∈ order := by
  constructor
  · intro lin
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp lin.runs
    exact ⟨⟨s, lin.nodup, lin.inRange, lin.noFailed, lin.respects, hs⟩, lin.complete⟩
  · intro ⟨⟨s, hp⟩, hc⟩
    exact ⟨hp.nodup, hp.inRange, hc, hp.noFailed, hp.respects, by rw [hp.runs]; rfl⟩

/-- The executable check decides the definition. -/
theorem witnessValid_iff (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) :
    witnessValid h step init order = true ↔ IsLinearization h step init order := by
  unfold witnessValid
  rw [Bool.and_eq_true, allComplete_iff, checkFrom_iff order (PartialLin.nil h step init),
    List.nil_append, isLinearization_iff]

/-- An order the check accepts is a linearization. -/
theorem witnessValid_sound (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) (hv : witnessValid h step init order = true) :
    IsLinearization h step init order :=
  (witnessValid_iff h step init order).mp hv

/-- The check accepts every linearization. -/
theorem witnessValid_complete (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) (lin : IsLinearization h step init order) :
    witnessValid h step init order = true :=
  (witnessValid_iff h step init order).mpr lin

/-! ## The search -/

/-- Operation `i` may go next: it is not placed, and no operation still to
be placed responded before it was invoked (the Oak search's `frontier`). A
failed operation holds nothing back: it precedes nothing, as in Oak, where
it is in the mask from the start and so never enters the frontier. -/
def minimal (h : List (Op α)) (order : List Nat) (i : Nat) : Bool :=
  !order.contains i &&
    (List.range h.length).all (fun j => order.contains j || !decide (Precedes h j i))

/-- The search without memoization: stop when every completed operation is
placed; otherwise try each minimal operation that did not fail and that the
model accepts, in index order, and backtrack. `fuel` bounds the depth; running out is `none`, as is
an exhausted search. -/
def search (h : List (Op α)) (step : σ → Op α → Option σ) :
    Nat → List Nat → σ → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, order, s =>
    if allComplete h order then some order
    else
      (List.range h.length).findSome? (fun i =>
        if minimal h order i then
          match h[i]? with
          | none => none
          | some op =>
            if op.failed then none
            else
              match step s op with
              | none => none
              | some s' => search h step fuel (order ++ [i]) s'
        else none)

/-- No operation outside `order` responded before one inside was invoked. -/
def Closed (h : List (Op α)) (order : List Nat) : Prop :=
  ∀ i ∈ order, ∀ j, j ∉ order → ¬ Precedes h j i

theorem Precedes.lt_left {h : List (Op α)} {i j : Nat} (hp : Precedes h i j) : i < h.length := by
  unfold Precedes at hp
  split at hp
  · rename_i a b ha hb
    exact (List.getElem?_eq_some_iff.mp ha).1
  · exact absurd hp id

theorem search_sound_from {h : List (Op α)} {step : σ → Op α → Option σ} {init : σ}
    (fuel : Nat) {order : List Nat} {s : σ} (hp : PartialLin h step init order s)
    (hclosed : Closed h order) {result : List Nat}
    (hs : search h step fuel order s = some result) : IsLinearization h step init result := by
  induction fuel generalizing order s with
  | zero => simp [search] at hs
  | succ fuel ih =>
    unfold search at hs
    split at hs
    · rename_i hall
      cases hs
      exact (isLinearization_iff h step init _).mpr ⟨⟨s, hp⟩, (allComplete_iff h _).mp hall⟩
    · obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hs
      split at hi
      · rename_i hmin
        split at hi
        · simp at hi
        · rename_i op hop
          split at hi
          · simp at hi
          rename_i hnf
          split at hi
          · simp at hi
          · rename_i s' hs'
            unfold minimal at hmin
            rw [Bool.and_eq_true, List.all_eq_true] at hmin
            have hnew : i ∉ order := by simpa using hmin.1
            have hmin' : ∀ j, j ∉ order → ¬ Precedes h j i := by
              intro j hj hpr
              have := hmin.2 j (List.mem_range.mpr hpr.lt_left)
              simp [hj, hpr] at this
            have hp' : PartialLin h step init (order ++ [i]) s' :=
              (hp.snoc_iff i s').mpr ⟨hnew, fun j hj => hclosed j hj i hnew, op, hop, by simpa using hnf, hs'⟩
            have hclosed' : Closed h (order ++ [i]) := by
              intro a ha j hj
              have hj' : j ∉ order := fun hm => hj (List.mem_append_left _ hm)
              rcases List.mem_append.mp ha with ha | ha
              · exact hclosed a ha j hj'
              · rw [List.mem_singleton.mp ha]
                exact hmin' j hj'
            exact ih hp' hclosed' hi
      · simp at hi

/-- Every order the search returns is a linearization of the history. -/
theorem search_sound (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ) (fuel : Nat)
    (order : List Nat) (hs : search h step fuel [] init = some order) :
    IsLinearization h step init order :=
  search_sound_from fuel (PartialLin.nil h step init)
    (fun _ hi => absurd hi List.not_mem_nil) hs

/-- An order this model search returns passes the witness check, the check
the Oak `linearizable` asserts before it answers LINEARIZABLE. (The Oak
search adds memoization, which is not modeled.) -/
theorem search_witnessValid (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ)
    (fuel : Nat) (order : List Nat) (hs : search h step fuel [] init = some order) :
    witnessValid h step init order = true :=
  witnessValid_complete h step init order (search_sound h step init fuel order hs)

/-- The search never returns an order that names a failed operation. -/
theorem search_no_failed (h : List (Op α)) (step : σ → Op α → Option σ) (init : σ) (fuel : Nat)
    (order : List Nat) (hs : search h step fuel [] init = some order)
    {i : Nat} (hi : i ∈ order) {op : Op α} (hop : h[i]? = some op) : op.failed = false :=
  linearization_no_failed (search_sound h step init fuel order hs) hi hop

/-! ## Failed operations do not matter -/

theorem runModel_congr (step : σ → Op α → Option σ) {h h' : List (Op α)} (order : List Nat)
    (hsame : ∀ i ∈ order, h'[i]? = h[i]?) (s : σ) :
    runModel step h' s order = runModel step h s order := by
  induction order generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have hi := hsame i List.mem_cons_self
    have hrest : ∀ j ∈ rest, h'[j]? = h[j]? := fun j hj => hsame j (List.mem_cons_of_mem _ hj)
    unfold runModel
    rw [hi]
    cases h[i]? with
    | none => rfl
    | some op =>
      dsimp only
      cases step s op with
      | none => rfl
      | some s' => exact ih hrest s'

/-- One direction of `failed_irrelevant`. -/
theorem failed_irrelevant_mp {h h' : List (Op α)} {step : σ → Op α → Option σ} {init : σ}
    {order : List Nat} (hlen : h.length = h'.length)
    (hagree : ∀ (i : Nat) (op : Op α), h[i]? = some op → op.failed = false → h'[i]? = some op)
    (hfailed : ∀ (i : Nat) (op : Op α), h[i]? = some op → op.failed = true →
      ∃ op' : Op α, h'[i]? = some op' ∧ op'.failed = true)
    (lin : IsLinearization h step init order) : IsLinearization h' step init order := by
  have hsame : ∀ i ∈ order, h'[i]? = h[i]? := by
    intro i hi
    have hlt := lin.inRange i hi
    have hop : h[i]? = some h[i] := List.getElem?_eq_getElem hlt
    rw [hop]
    exact hagree i _ hop (lin.noFailed i hi _ hop)
  refine ⟨lin.nodup, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hlen]; exact lin.inRange i hi
  · intro i hc
    apply lin.complete
    have hlt : i < h.length := by rw [hlen]; exact hc.lt
    have hop : h[i]? = some h[i] := List.getElem?_eq_getElem hlt
    obtain ⟨op', hop', hd', hf'⟩ := (complete_iff h' i).mp hc
    refine (complete_iff h i).mpr ⟨op', ?_, hd', hf'⟩
    cases hf : h[i].failed with
    | false =>
      have := hagree i _ hop hf
      rw [hop'] at this
      rw [hop, Option.some.inj this]
    | true =>
      obtain ⟨op'', hop'', hf''⟩ := hfailed i _ hop hf
      rw [hop'] at hop''
      rw [Option.some.inj hop'', hf''] at hf'
      cases hf'
  · intro i hi op hop
    rw [hsame i hi] at hop
    exact lin.noFailed i hi op hop
  · refine lin.respects.imp_of_mem ?_
    intro a b ha hb hnot hpr
    apply hnot
    unfold Precedes at hpr ⊢
    rw [hsame a ha, hsame b hb] at hpr
    exact hpr
  · rw [runModel_congr step order hsame]; exact lin.runs

/-- Failed operations stay in the history but do not matter: if two
histories have the same length, agree on every operation that did not fail
in the first, and both record a failure wherever the first does, they have
the same linearizations. The invocation time, response time and payload of a
failed operation are therefore irrelevant. -/
theorem failed_irrelevant {h h' : List (Op α)} (step : σ → Op α → Option σ) (init : σ)
    (order : List Nat) (hlen : h.length = h'.length)
    (hagree : ∀ (i : Nat) (op : Op α), h[i]? = some op → op.failed = false → h'[i]? = some op)
    (hfailed : ∀ (i : Nat) (op : Op α), h[i]? = some op → op.failed = true →
      ∃ op' : Op α, h'[i]? = some op' ∧ op'.failed = true) :
    IsLinearization h step init order ↔ IsLinearization h' step init order := by
  constructor
  · exact failed_irrelevant_mp hlen hagree hfailed
  · refine failed_irrelevant_mp hlen.symm ?_ ?_
    · intro i op' hop' hf'
      have hlt : i < h.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hop').1
      have hop : h[i]? = some h[i] := List.getElem?_eq_getElem hlt
      cases hf : h[i].failed with
      | false =>
        have := hagree i _ hop hf
        rw [hop'] at this
        rw [hop, Option.some.inj this]
      | true =>
        obtain ⟨op'', hop'', hf''⟩ := hfailed i _ hop hf
        rw [hop'] at hop''
        rw [Option.some.inj hop'', hf''] at hf'
        cases hf'
    · intro i op' hop' hf'
      have hlt : i < h.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hop').1
      have hop : h[i]? = some h[i] := List.getElem?_eq_getElem hlt
      refine ⟨h[i], hop, ?_⟩
      cases hf : h[i].failed with
      | true => rfl
      | false =>
        have := hagree i _ hop hf
        rw [hop'] at this
        rw [Option.some.inj this, hf] at hf'
        cases hf'

/-! ## A register, and the outcomes on small histories -/

/-- What a register operation recorded: a write of a value, or a read and
the value it returned. -/
inductive RegOp where
  | write (v : Nat)
  | read (v : Nat)

/-- The register model: a write sets the state; a read that responded must
have returned the state; the result of a pending read is unconstrained. -/
def regStep (s : Nat) (op : Op RegOp) : Option Nat :=
  match op.payload with
  | .write v => some v
  | .read v =>
    match op.done with
    | none => some s
    | some _ => if v = s then some s else none

/-- A pending write of 1, concurrent with a completed read. -/
def pendingWrite (seen : Nat) : List (Op RegOp) :=
  [⟨1, none, false, .write 1⟩, ⟨2, some 3, false, .read seen⟩]

/-- A write of 1 that responded at time 2, failed or not, then a read that
returned 1. -/
def writeThenRead (failed : Bool) : List (Op RegOp) :=
  [⟨1, some 2, failed, .write 1⟩, ⟨3, some 4, false, .read 1⟩]

/-- A pending write may be placed: the read saw its value. -/
theorem example_pending_placed : witnessValid (pendingWrite 1) regStep 0 [0, 1] = true := by
  decide

/-- A pending write may be left out: the read saw the initial value. -/
theorem example_pending_omitted : witnessValid (pendingWrite 0) regStep 0 [1] = true := by
  decide

/-- An order that places a failed write is rejected, though the same order
is accepted when the write succeeded. -/
theorem example_failed_rejected :
    witnessValid (writeThenRead true) regStep 0 [0, 1] = false ∧
      witnessValid (writeThenRead false) regStep 0 [0, 1] = true := by
  decide

/-- A read that returned the value of a failed write has no linearization
the search can find: with two operations, fuel 3 is enough to place both
and stop, and the search exhausts every branch, where with the write
successful it finds the order. -/
theorem example_failed_write_unobserved :
    search (writeThenRead true) regStep 3 [] 0 = none ∧
      search (writeThenRead false) regStep 3 [] 0 = some [0, 1] := by
  decide

/-- The stress counter returns the new state after each increment. Its
    histories start at zero and have at most 64 entries, within u64. -/
def increment (s : Nat) (op : Op Nat) : Option Nat :=
  if op.payload = s + 1 then some (s + 1) else none

private theorem increment_result_at (h : List (Op Nat)) (order : List Nat)
    (s p i : Nat) (op : Op Nat) (valid : (runModel increment h s order).isSome)
    (pos : order[p]? = some i) (obs : h[i]? = some op) :
    op.payload = s + p + 1 := by
  induction order generalizing s p with
  | nil => simp at pos
  | cons head tail ih =>
    cases found : h[head]? with
    | none => simp [runModel, found] at valid
    | some first =>
      by_cases step : first.payload = s + 1
      · simp only [runModel, found, increment, step, ↓reduceIte] at valid
        cases p with
        | zero =>
          simp at pos
          subst i
          rw [found] at obs
          cases obs
          simpa using step
        | succ p =>
          have result := ih (s+1) p valid pos
          omega
      · simp [runModel, found, increment, step] at valid

/-- Two different completed increments with the same returned value refute
    every linearization, including when the bounded search was inconclusive. -/
theorem duplicate_increment_refutes (h : List (Op Nat)) (order : List Nat)
    (i j : Nat) (different : i ≠ j) (ci : Complete h i) (cj : Complete h j)
    (a b : Op Nat) (ha : h[i]? = some a) (hb : h[j]? = some b)
    (same : a.payload = b.payload) : ¬IsLinearization h increment 0 order := by
  intro lin
  obtain ⟨p, hp⟩ := List.getElem?_of_mem (lin.complete i ci)
  obtain ⟨q, hq⟩ := List.getElem?_of_mem (lin.complete j cj)
  have ra := increment_result_at h order 0 p i a lin.runs hp ha
  have rb := increment_result_at h order 0 q j b lin.runs hq hb
  have eq : p = q := by omega
  subst q
  rw [hp] at hq
  exact different (Option.some.inj hq)

end Oak.Linearizability
