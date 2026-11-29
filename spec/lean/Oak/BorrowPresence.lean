namespace Oak.BorrowPresence

/-! A finite state represents a storage expression in context or an instantiated
nominal payload. A transfer describes which additional states carry borrows
when given the currently known positives. -/

abbrev Facts (α : Type) := α → Bool

def Included (s t : Facts α) : Prop := ∀ x, s x = true → t x = true

def Monotone (f : Facts α → Facts α) : Prop := ∀ s t, Included s t → Included (f s) (f t)

def Closed (f : Facts α → Facts α) (s : Facts α) : Prop := Included (f s) s

def advance (f : Facts α → Facts α) (s : Facts α) : Facts α := fun x => s x || f s x

def iterate (f : Facts α → Facts α) : Nat → Facts α → Facts α
  | 0, s => s
  | n+1, s => iterate f n (advance f s)

def solve (nodes : List α) (f : Facts α → Facts α) : Facts α :=
  iterate f nodes.length (fun _ => false)

private theorem count_strict {p q : α → Bool} (xs : List α)
    (sub : ∀ x, p x = true → q x = true)
    (witness : ∃ x ∈ xs, q x = true ∧ p x = false) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at witness
  | cons x xs ih =>
    have le : xs.countP p ≤ xs.countP q := List.countP_mono_left (fun y _ => sub y)
    obtain ⟨y, hy, hq, hp⟩ := witness
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [hq, hp]; omega
    · have lt := ih ⟨y, hy, hq, hp⟩
      cases hpx : p x <;> cases hqx : q x <;>
        simp_all <;> omega

private theorem iterate_fixed (h : advance f s = s) : ∀ n, iterate f n s = s
  | 0 => rfl
  | n+1 => by rw [iterate, h, iterate_fixed h n]

private theorem fixed_closed (h : advance f s = s) : Closed f s := by
  intro x hx
  have := congrFun h x
  simpa [advance, hx] using this.symm

/-- A pass either stabilizes or removes at least one provisional negative.
A list covering every state therefore bounds the number of growing passes.
The list may contain repeated states. -/
theorem bounded_stability (nodes : List α) (covers : ∀ x, x ∈ nodes)
    (f : Facts α → Facts α) (s : Facts α) (fuel : Nat)
    (enough : nodes.countP (fun x => !(s x)) ≤ fuel) :
    Closed f (iterate f fuel s) := by
  induction fuel generalizing s with
  | zero =>
    intro x _
    have zero : nodes.countP (fun y => !(s y)) = 0 := by omega
    have := List.countP_eq_zero.mp zero x (covers x)
    simpa [iterate] using this
  | succ n ih =>
    by_cases stable : advance f s = s
    · rw [iterate_fixed stable]
      exact fixed_closed stable
    · have witness : ∃ x ∈ nodes, s x = false ∧ advance f s x = true := by
        apply Classical.byContradiction
        intro none
        apply stable
        funext x
        cases hs : s x with
        | true => simp [advance, hs]
        | false =>
          cases ha : advance f s x with
          | false => rfl
          | true => exact False.elim (none ⟨x, covers x, hs, ha⟩)
      have lt : nodes.countP (fun x => !(advance f s x)) < nodes.countP (fun x => !(s x)) := by
        apply count_strict
        · intro x hx
          simp [advance] at hx
          simp [hx.1]
        · obtain ⟨x, hx, hs, ha⟩ := witness
          exact ⟨x, hx, by simp [hs], by simp [ha]⟩
      exact ih _ (by omega)

private theorem iterate_preserves (safe : ∀ u, Included u t → Included (f u) t)
    (n : Nat) (sub : Included s t) : Included (iterate f n s) t := by
  induction n generalizing s with
  | zero => exact sub
  | succ n ih =>
    apply ih
    intro x hx
    rcases Bool.or_eq_true_iff.mp hx with old | new
    · exact sub x old
    · exact safe _ sub x new

/-- A pass may discover positives in any order and revisit earlier negatives.
For a particular implementation the obligations are to preserve every
semantic upper bound and to establish semantic closure when no marks grow.

The finite state set and these obligations are explicit here. Connecting the
Go checker's demand-driven traversal and nominal cache keys to them requires
a separate refinement proof. -/
theorem solve_with_pass (nodes : List α) (covers : ∀ x, x ∈ nodes)
    (pass semantics : Facts α → Facts α)
    (safe : ∀ t, Closed semantics t → ∀ s, Included s t → Included (pass s) t)
    (settled : ∀ s, Closed pass s → Closed semantics s) (x : α) :
    solve nodes pass x = true ↔ ∀ t, Closed semantics t → t x = true := by
  constructor
  · intro found t closed
    exact iterate_preserves (safe _ closed) nodes.length (fun _ h => by contradiction) x found
  · intro forced
    exact forced _ (settled _ (bounded_stability nodes covers pass _ _ List.countP_le_length))

/-- Synchronous advancement by any monotone storage transfer yields its
least closed interpretation. -/
theorem solve_least (nodes : List α) (covers : ∀ x, x ∈ nodes)
    (f : Facts α → Facts α) (mono : Monotone f) (x : α) :
    solve nodes f x = true ↔ ∀ t, Closed f t → t x = true :=
  solve_with_pass nodes covers f f
    (fun _ closed _ sub i found => closed i (mono _ _ sub i found))
    (fun _ closed => closed) x

/-- Following a payload or field edge finitely many times reaches a descriptor. -/
inductive Carries (descriptor : α → Bool) (children : α → List α) : α → Prop where
  | direct {x} : descriptor x = true → Carries descriptor children x
  | child {x y} : y ∈ children x → Carries descriptor children y → Carries descriptor children x

def graphStep (descriptor : α → Bool) (children : α → List α) (s : Facts α) : Facts α :=
  fun x => descriptor x || (children x).any s

/-- Shared children, self-loops, and cycles all have the same finite-witness
semantics. A final negative excludes every path to a stored descriptor. -/
theorem graph_exact (nodes : List α) (covers : ∀ x, x ∈ nodes)
    (descriptor : α → Bool) (children : α → List α) (x : α) :
    solve nodes (graphStep descriptor children) x = true ↔ Carries descriptor children x := by
  classical
  have mono : Monotone (graphStep descriptor children) := by
    intro s t sub i hi
    simp only [graphStep, Bool.or_eq_true, List.any_eq_true] at hi ⊢
    rcases hi with direct | ⟨j, mem, marked⟩
    · exact Or.inl direct
    · exact Or.inr ⟨j, mem, sub j marked⟩
  rw [solve_least nodes covers _ mono]
  constructor
  · intro forced
    let t : Facts α := fun i => decide (Carries descriptor children i)
    have closed : Closed (graphStep descriptor children) t := by
      intro i hi
      simp only [graphStep, Bool.or_eq_true, List.any_eq_true, t, decide_eq_true_eq] at hi ⊢
      rcases hi with direct | ⟨j, mem, witness⟩
      · exact .direct direct
      · exact .child mem witness
    exact of_decide_eq_true (forced t closed)
  · intro witness t closed
    induction witness with
    | direct h => exact closed _ (by simp [graphStep, h])
    | child mem _ ih => exact closed _ (by simp [graphStep]; exact Or.inr ⟨_, mem, ih⟩)

end Oak.BorrowPresence
