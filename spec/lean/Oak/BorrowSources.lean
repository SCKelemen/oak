import Oak.BorrowPresence

namespace Oak.BorrowSources

/-- A storage graph may share nodes and contain cycles. A nominal application
binds the body's parameter slots to the actual arguments in the caller. -/
inductive Rule (Node : Type) where
  | owned
  | descriptor
  | parameter (slot : Nat)
  | fields (children : List Node)
  | apply (body : Node) (arguments : List Node)

abbrev Bindings := Nat → Bool

def empty : Bindings := fun _ => false
def singleton (slot : Nat) : Bindings := fun i => decide (i = slot)

/-- Full input-vector semantics at a finite unfolding of the storage graph. -/
def eval (rule : Node → Rule Node) : Nat → Node → Bindings → Bool
  | 0, _, _ => false
  | n+1, x, env =>
    match rule x with
    | .owned => false
    | .descriptor => true
    | .parameter i => env i
    | .fields xs => xs.any fun y => eval rule n y env
    | .apply body args =>
      eval rule n body fun i => args[i]?.any fun arg => eval rule n arg env

/-- A witness records either a descriptor in this graph or a particular
caller parameter. For an application the latter witness must pass through
a stored parameter of its body and an actual argument supplying that slot. -/
def Source (rule : Node → Rule Node) : Nat → Node → Option Nat → Prop
  | 0, _, _ => False
  | n+1, x, origin =>
    match rule x with
    | .owned => False
    | .descriptor => origin = none
    | .parameter i => origin = some i
    | .fields xs => ∃ y ∈ xs, Source rule n y origin
    | .apply body args =>
      (origin = none ∧ Source rule n body none) ∨
        ∃ i arg, args[i]? = some arg ∧ Source rule n body (some i) ∧ Source rule n arg origin

private theorem option_any (o : Option α) (p : α → Bool) :
    o.any p = true ↔ ∃ a, o = some a ∧ p a = true := by
  cases o <;> simp

theorem source_exact (rule : Node → Rule Node) (fuel : Nat) (x : Node) (env : Bindings) :
    eval rule fuel x env = true ↔
      Source rule fuel x none ∨ ∃ i, Source rule fuel x (some i) ∧ env i = true := by
  induction fuel generalizing x env with
  | zero => simp [eval, Source]
  | succ n ih =>
    cases h : rule x with
    | owned => simp [eval, Source, h]
    | descriptor => simp [eval, Source, h]
    | parameter i => simp [eval, Source, h]
    | fields xs =>
      simp only [eval, Source, h, List.any_eq_true, ih]
      grind
    | apply body args =>
      simp only [eval, Source, h]
      rw [ih]
      simp only [option_any]
      constructor
      · rintro (base | ⟨i, stored, arg, lookup, present⟩)
        · exact Or.inl (Or.inl ⟨trivial, base⟩)
        · rcases (ih _ _).mp present with intrinsic | ⟨j, depends, enabled⟩
          · exact Or.inl (Or.inr ⟨i, arg, lookup, stored, intrinsic⟩)
          · exact Or.inr ⟨j, Or.inr ⟨i, arg, lookup, stored, depends⟩, enabled⟩
      · rintro ((⟨_, base⟩ | ⟨i, arg, lookup, stored, intrinsic⟩) | ⟨j, base | dep, enabled⟩)
        · exact Or.inl base
        · exact Or.inr ⟨i, stored, arg, lookup, (ih _ _).mpr (Or.inl intrinsic)⟩
        · cases base.1
        · obtain ⟨i, arg, lookup, stored, depends⟩ := dep
          exact Or.inr ⟨i, stored, arg, lookup, (ih _ _).mpr (Or.inr ⟨j, depends, enabled⟩)⟩

/-- Nominal arity does not require enumerating combinations of borrowed
arguments. Every positive has an intrinsic witness or a single borrowed input. -/
theorem empty_or_singleton (rule : Node → Rule Node) (fuel : Nat) (x : Node) (env : Bindings) :
    eval rule fuel x env = true ↔ eval rule fuel x empty = true ∨
      ∃ i, env i = true ∧ eval rule fuel x (singleton i) = true := by
  simp only [source_exact, empty, singleton, decide_eq_true_eq, Bool.false_eq_true,
    and_false, exists_false, or_false]
  grind

/-- Evaluation using the empty and one-parameter contexts at each application.
The argument, like the body, is evaluated in its lexical environment. -/
def evalSplit (rule : Node → Rule Node) : Nat → Node → Bindings → Bool
  | 0, _, _ => false
  | n+1, x, env =>
    match rule x with
    | .owned => false
    | .descriptor => true
    | .parameter i => env i
    | .fields xs => xs.any fun y => evalSplit rule n y env
    | .apply body args =>
      evalSplit rule n body empty || (List.range args.length).any fun i =>
        (args[i]?.any fun arg => evalSplit rule n arg env) && evalSplit rule n body (singleton i)

/-- Splitting the contexts gives the same answer at every unfolding depth,
including in the presence of mutually recursive definitions. -/
theorem split_exact (rule : Node → Rule Node) (fuel : Nat) (x : Node) (env : Bindings) :
    evalSplit rule fuel x env = eval rule fuel x env := by
  induction fuel generalizing x env with
  | zero => rfl
  | succ n ih =>
    cases h : rule x <;> simp only [eval, evalSplit, h, ih]
    rename_i body args
    apply Bool.eq_iff_iff.mpr
    rw [empty_or_singleton rule n body (fun i => args[i]?.any fun arg => eval rule n arg env)]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_range, option_any]
    grind [List.getElem?_eq_some_iff]

/-- Unbounded finite-witness semantics agrees even when no fixed unfolding
depth is supplied by the caller. -/
theorem finite_witness_exact (rule : Node → Rule Node) (x : Node) (env : Bindings) :
    (∃ fuel, evalSplit rule fuel x env = true) ↔ ∃ fuel, eval rule fuel x env = true := by
  simp only [split_exact]

/-- The finite solver uses the caller's binding at the root. Inside an
application it needs only the empty binding or one of the available slots. -/
inductive Context (width : Nat) where
  | caller | owned | argument (index : Fin width)
  deriving DecidableEq, Repr

def Context.bindings (root : Bindings) : Context width → Bindings
  | .caller => root
  | .owned => empty
  | .argument i => singleton i.val

def transfer (rule : Node → Rule Node) (root : Bindings)
    (facts : BorrowPresence.Facts (Node × Context width)) :
    BorrowPresence.Facts (Node × Context width) := fun (x, c) =>
  match rule x with
  | .owned => false
  | .descriptor => true
  | .parameter i => c.bindings root i
  | .fields xs => xs.any fun y => facts (y, c)
  | .apply body args =>
    facts (body, .owned) || (List.finRange width).any fun i =>
      (args[i.val]?.any fun arg => facts (arg, c)) && facts (body, .argument i)

private theorem transfer_mono (rule : Node → Rule Node) (root : Bindings) :
    BorrowPresence.Monotone (transfer (width := width) rule root) := by
  intro s t sub ⟨x,c⟩ found
  cases h : rule x <;>
    simp only [transfer, h, List.any_eq_true, Bool.or_eq_true,
      Bool.and_eq_true, option_any] at found ⊢ <;> grind [BorrowPresence.Included]

private def level (rule : Node → Rule Node) (root : Bindings) (n : Nat) :
    BorrowPresence.Facts (Node × Context width) := fun (x,c) => evalSplit rule n x (c.bindings root)

private theorem unfold_level (rule : Node → Rule Node) (root : Bindings)
    (fits : ∀ x body args, rule x = .apply body args → args.length ≤ width) (n : Nat) :
    transfer rule root (level (width := width) rule root n) = level rule root (n+1) := by
  funext ⟨x,c⟩
  cases h : rule x <;> simp only [transfer, level, evalSplit, h, Context.bindings]
  rename_i body args
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_finRange,
    true_and, List.mem_range, option_any]
  have bound := fits x body args h
  constructor
  · rintro (base | ⟨i, ⟨a, ha, hval⟩, hi⟩)
    · exact Or.inl base
    · exact Or.inr ⟨i.val, (List.getElem?_eq_some_iff.mp ha).1, ⟨a,ha,hval⟩,hi⟩
  · rintro (base | ⟨i, inArgs, harg, hi⟩)
    · exact Or.inl base
    · exact Or.inr ⟨⟨i,by omega⟩,harg,hi⟩

private theorem iterate_next (f : BorrowPresence.Facts α → BorrowPresence.Facts α)
    (s : BorrowPresence.Facts α) (n : Nat) :
    BorrowPresence.iterate f (n+1) s = BorrowPresence.advance f (BorrowPresence.iterate f n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih _

/-- The finite fixed point is exact for the full generic storage semantics
at any depth. The supplied list covers the expression/context pairs; its
size can be bounded by the graph size times (maximum arity + 2). -/
theorem solve_exact (rule : Node → Rule Node) (root : Bindings)
    (states : List (Node × Context width)) (covers : ∀ s, s ∈ states)
    (fits : ∀ x body args, rule x = .apply body args → args.length ≤ width)
    (x : Node) (c : Context width) :
    BorrowPresence.solve states (transfer rule root) (x,c) = true ↔
      ∃ fuel, eval rule fuel x (c.bindings root) = true := by
  let step := transfer (width := width) rule root
  let l := level (width := width) rule root
  have next (n) : step (l n) = l (n+1) := unfold_level rule root fits n
  have mono := transfer_mono (width := width) rule root
  have grows (n) : BorrowPresence.Included (l n) (l (n+1)) := by
    induction n with
    | zero => intro ⟨y,c⟩ no; cases no
    | succ n ih => rw [← next n, ← next (n+1)]; exact mono _ _ ih
  have iterations (n) : BorrowPresence.iterate step n (fun _ => false) = l n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_next, ih]
      funext y
      simp only [BorrowPresence.advance, next]
      cases h : l n y <;> simp [h, grows n y]
  constructor
  · intro found
    refine ⟨states.length, ?_⟩
    rw [← split_exact]
    exact (show l states.length (x,c) = true from (iterations _ ▸ found))
  · rintro ⟨n, witness⟩
    apply (BorrowPresence.solve_least states covers step mono (x,c)).mpr
    intro t closed
    have sound (i) : BorrowPresence.Included (l i) t := by
      induction i with
      | zero => intro ⟨_,_⟩ no; cases no
      | succ i ih => rw [← next i]; exact fun y hy => closed y (mono _ _ ih y hy)
    exact sound n _ (by simpa only [level, l, split_exact] using witness)

end Oak.BorrowSources
